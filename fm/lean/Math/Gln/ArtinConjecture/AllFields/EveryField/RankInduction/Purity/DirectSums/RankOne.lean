import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.Points
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisDerivations
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.DirectSums
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Summands₂
open Ideal.Quotient (mkₐ eq_zero_iff_mem)
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b c k : ℕ} {S : D.K.Lev} {C : Cut n}
  {R B U : Type} [CommRing R] [CommRing B] [Algebra O B] [CommRing U] [Algebra O U] {W : WildPrime D.K → ℕ → Option ℤ}

def NoFrame : SCo D.K n → Prop | .j _ _ => False | _ => True

theorem frame_iff [IsLocalRing R] {t} {x j c : El 0 R} (m : (ElementCoordinate.y 0 0).val j ∈ maximalIdeal R) : groupLaw₂ t x j = groupLaw₂ t j c ↔ x.y 0 0 = c.y 0 0 := by
  have u : IsUnit (j.y 0 0) := by simpa [ElementCoordinate.val] using isUnit_one_sub_self_of_mem_nonunits _ ((maximalIdeal R).neg_mem m)
  rw [El.ext_iff, and_iff_left (Subsingleton.elim ..)]
  simp [← Matrix.ext_iff, orderMul_apply, mul_comm (x.y 0 0), u.mul_right_inj]

theorem reframe [IsCNL B] [Res O B] {f g : 𝒰 O D.K 0 →ₐ[O] B} (l : Cond.all O 0 {} S ≤ RingHom.ker f) (h : ∀ a, NoFrame a → g (Ser.X O a) = f (Ser.X O a)) :
    Cond.all O 0 {} S ≤ RingHom.ker g ∧ g.comp (data O D.K 0) = f.comp (data O D.K 0) := by
  have key {W} (P Q : Sol D.K 0 B) (m : ∀ a, P.co a ∈ maximalIdeal B) (m' : ∀ a, Q.co a ∈ maximalIdeal B) (h : ∀ a, NoFrame a → Q.co a = P.co a) (G : Good O S W P) :
      Good O S W Q ∧ Q.dat = P.dat := by
    have : Q.co = Sol.co { P with j := Q.j } := funext fun a => by have := h a; cases a; exacts [this trivial, this trivial, this trivial, rfl]
    rw [← of_co Q, this, of_co]
    exact ⟨⟨⟨G.sol.1, G.sol.rep, G.sol.unr, G.sol.chart, G.sol.η_zero, fun v g => (frame_iff (m' (.j v (.y 0 0)))).2 ((frame_iff (m (.j v (.y 0 0)))).1 (G.sol.frame v g))⟩,
      G.w, G.tri, G.chr, G.tors, G.wt⟩, rfl⟩
  obtain ⟨G, e⟩ := key _ _ (pt_mem f) (pt_mem g) (by simpa only [pt_co] using h) (good l)
  exact ⟨G.sheet, Ser.hom_ext _ _ fun a => by simp only [AlgHom.comp_apply, ← dat_co, e]⟩

theorem var_mem (a) (h : NoFrame a) : Ser.X O a ∈ rng (data O D.K 0) (Cond.all O 0 {} S) := by
  have d (a) : (uS O D.K 0).dat.co a = data O D.K 0 (Ser.X O a) := dat_co (.id O _) a
  have m (a) : (uS O D.K 0).dat.co a ∈ rng (data O D.K 0) (Cond.all O 0 {} S) := mem_rng.2 ⟨Ser.X O a, by simp [d]⟩
  have e : ∀ a : ElementCoordinate 0, a = .y 0 0 := by rintro (⟨i, l⟩ | j); exacts [by congr <;> omega, j.elim0]
  rw [← universalSolution_coord_eq_X]
  rcases a with (a | j | ⟨v, g, a⟩) | ⟨g, a⟩ | ⟨v, i⟩ | _
  · exact m (.par a)
  · exact j.elim0
  · refine mem_rng.2 ⟨Ser.X O (.par (.δ v g 0)), sub_mem_comm_iff.1 (Ideal.mem_sup_right ?_)⟩
    rw [← d, e a]
    simpa [Sol.co, Loc.co, Dat.co, Par.co, Sol.dat, ElementCoordinate.val] using Cond.Eqn.mem (O := O) (𝔠 := {}) (P := (uS O D.K 0).toLoc) (.chr v g 0)
  · refine mem_rng.2 ⟨(uT O D.K 0).T S g - 1, Ideal.mem_sup_left ?_⟩
    rw [e a]
    simpa [Sol.co, ElementCoordinate.val, Matrix.trace, Sol.mat, toMat_apply] using data_T (O := O) (n := 0) S g
  · exact m (.η v i)
  · exact h.elim

theorem exists_sec (ne : Cond.all O 0 {} S ≠ ⊤) : ∃ σ : 𝒰 O D.K 0 →ₐ[O] 𝕋 O D.K 0, Cond.all O 0 {} S ≤ (hecke (Cond.all O 0 {} S)).comap σ ∧
    (∀ r, σ (data O D.K 0 r) - r ∈ hecke (Cond.all O 0 {} S)) ∧ ∀ a, NoFrame a → data O D.K 0 (σ (Ser.X O a)) - Ser.X O a ∈ Cond.all O 0 {} S := by
  classical
  have := isCNL_quotient_of_all_le le_rfl ne
  obtain ⟨ν, hν⟩ := AnalyticLocalRing.ex (O := O) (fun a : SCo D.K 0 => if NoFrame a then Ser.X O a else 0) fun a => ite_mem.2 ⟨fun _ => Ser.X_mem a, fun _ => zero_mem _⟩
  obtain ⟨σ, h⟩ := exists_factor (q := data O D.K 0) ne ν fun a => by rw [hν]; exact ite_mem.2 ⟨var_mem a, fun _ => zero_mem _⟩
  have v (a) (n : NoFrame a) : data O D.K 0 (σ (Ser.X O a)) - Ser.X O a ∈ Cond.all O 0 {} S := by simpa only [hν, if_pos n] using h (Ser.X O a)
  obtain ⟨k, e⟩ := reframe (g := (mkₐ O (Cond.all O 0 {} S)).comp ((data O D.K 0).comp σ)) (le_ker_mk le_rfl) fun a n => Ideal.Quotient.eq.2 (v a n)
  refine ⟨σ, fun r m => ?_, fun r => ?_, v⟩ <;> simp only [Ideal.mem_comap, map_sub]
  exacts [eq_zero_iff_mem.1 (k m), Ideal.Quotient.eq.1 (AlgHom.congr_fun e r)]

theorem noeth_one (ne : Cond.all O 0 {} S ≠ ⊤) : IsNoetherianRing (𝕋 O D.K 0 ⧸ hecke (Cond.all O 0 {} S)) := by
  have := isCNL_quotient_of_all_le le_rfl ne
  obtain ⟨σ, l, e, -⟩ := exists_sec ne
  exact isNoetherianRing_of_surjective _ _ (Ideal.quotientMapₐ _ σ l).toRingHom
    (Ideal.Quotient.mk_surjective.forall.2 fun r => ⟨Ideal.Quotient.mk _ (data O D.K 0 r), Ideal.Quotient.eq.2 (e r)⟩)

theorem lift_one [IsCNL B] [Res O B] [IsCNL U] [Res O U] (z : k = 0) {ε : B →ₐ[O] U} (s : Function.Surjective ε) {x : 𝒰 O D.K k →ₐ[O] U} (kx : Cond.all O k {} S ≤ RingHom.ker x)
    (g : 𝕋 O D.K k →ₐ[O] B) (kg : hecke (Cond.all O k {} S) ≤ RingHom.ker g) (c : ε.comp g = x.comp (data O D.K k)) :
    ∃ y : 𝒰 O D.K k →ₐ[O] B, Cond.all O k {} S ≤ RingHom.ker y ∧ ε.comp y = x ∧ y.comp (data O D.K k) = g := by
  subst z
  obtain ⟨σ, l, e, v⟩ := exists_sec (ne_top_of_le_ne_top (RingHom.ker_ne_top x) kx)
  have key (a) : ∃ r, ε r = x (Ser.X O a) ∧ (NoFrame a → r = g (σ (Ser.X O a))) := by
    by_cases n : NoFrame a
    · exact ⟨g (σ (Ser.X O a)), (AlgHom.congr_fun c _).trans ((RingHom.sub_mem_ker_iff x).1 (kx (v a n))), fun _ => rfl⟩
    · exact (s _).imp fun _ e => ⟨e, fun h => (n h).elim⟩
  choose r h₁ h₂ using key
  obtain ⟨y, hy⟩ := AnalyticLocalRing.ex (O := O) r fun a u => Ser.X_mem a (.of_map x _ (h₁ a ▸ u.map ε))
  obtain ⟨k, d⟩ := reframe (f := g.comp σ) (g := y) (fun _ m => kg (l m)) fun a n => (hy a).trans (h₂ a n)
  exact ⟨y, k, Ser.hom_ext _ _ fun a => by rw [AlgHom.comp_apply, hy, h₁], d.trans (AlgHom.ext fun r => (RingHom.sub_mem_ker_iff g).1 (kg (e r)))⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.DirectSums
