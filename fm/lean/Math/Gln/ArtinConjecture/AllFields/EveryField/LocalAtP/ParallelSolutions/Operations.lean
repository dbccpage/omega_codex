import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ChangeOfRings
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Summand
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble Gal RankInduction₂ IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {J J' R R' Λ : Type} {n k c : ℕ} [CommRing R] [CommRing R'] [CommRing Λ] [Algebra Λ R]
  {d : Exp J n} {H : Subgroup (𝔾 p)} {S : D.K.Lev} {P : Pl D J n R} {I : Ideal R}

theorem Tr.exists_up (v : WildPrime D.K) : ∃ u : WildPrime D.K, up u.1 ∧ u.1.place ∈ v.1.place.prime D.F := by
  obtain ⟨g, m, u⟩ : ∃ g ∈ D.F.toSubgroup, g • v.1.place ∈ D.E.P := by
    by_cases h : v.1.place ∈ D.E.P
    · exact ⟨1, one_mem _, by rwa [one_smul]⟩
    · exact ⟨complexConjugation p, by simpa using D.real 1, (D.E.smul_mem_P' (by simpa using D.E.complex 1)).2 ⟨v.2, h⟩⟩
  obtain ⟨b, mb, e⟩ := D.K.prime_eq_iff.1 (D.K.prime_place (D.K.prime (g • v.1.place)))
  generalize D.K.prime (g • v.1.place) = w at e
  obtain ⟨a, ma, u⟩ := u
  have le : D.K.G ≤ D.E.E.toSubgroup ∧ D.K.G ≤ D.F.toSubgroup := ⟨D.K.le, D.K_le_F⟩
  have u : w.place ∈ D.E.P := ⟨b * a, Subgroup.mul_mem _ (le.1 mb) ma, by rw [mul_smul, u, e]⟩
  exact ⟨⟨w, D.E.P_subset u⟩, by simpa [up] using u, b * g, Subgroup.mul_mem _ (le.2 mb) m, by rw [mul_smul, e]⟩

theorem carry_spec (v : WildPrime D.K) : up (base D v).1 ∧ carry D v ∈ D.F ∧ carry D v • (base D v).1.place = v.1.place := by
  obtain ⟨u, g, m, e⟩ : up (base D v).1 ∧ (base D v).1.place ∈ v.1.place.prime D.F.toSubgroup := Classical.epsilon_spec (Tr.exists_up v)
  refine ⟨u, ?_⟩
  unfold carry; split_ifs with h
  · exact ⟨one_mem _, by rw [h, one_smul]⟩
  · exact Classical.epsilon_spec (p := fun g => g ∈ D.F ∧ g • (base D v).1.place = v.1.place) ⟨g⁻¹, inv_mem m, inv_smul_eq_iff.2 e.symm⟩

theorem base_eq_of_carry {v : WildPrime D.K} (m : carry D v ∈ D.K.G) : base D v = v :=
  Subtype.ext (by simpa using (D.K.prime_eq_iff.2 ⟨_, m, (carry_spec v).2.2⟩).symm)

theorem Pl.push_mem (m : ∀ a, P.co a ∈ I) {f : Mat n R → Mat k R} {e} {t : Fin k → R} {η : TamePrime D.K → Fin (k + 1) → R} {l : J' → R} (hf : ∀ y : Mat n R, (∀ i j, (y - 1) i j ∈ I) → ∀ i j, (f y - 1) i j ∈ I)
    (ht : ∀ j, t j ∈ I) (hl : ∀ a, l a ∈ I) (hη : ∀ v i, η v i ∈ I) : ∀ a, (P.push f e t l η).co a ∈ I := by
  have el {g : El n R} (m : ∀ a : ElementCoordinate n, a.val g ∈ I) : ∀ a : ElementCoordinate k, a.val ⟨f g.y, 0⟩ ∈ I
    | .y i j => hf _ (fun i j => m (.y i j)) i j
    | .e _ => zero_mem I
  rintro ((((_ | ⟨v, g, i⟩) | j | ⟨v, g, a⟩) | ⟨g, a⟩ | ⟨v, i⟩ | ⟨v, a⟩) | a | ⟨g, i, j⟩)
  exacts [m (.inl (.loc (.par .w))), m (.inl (.loc (.par (.δ v g (e i))))), ht j, el (fun a => m (.inl (.loc (.c v g a)))) a, el (fun a => m (.inl (.x g a))) a,
    hη v i, el (fun a => m (.inl (.j v a))) a, hl a, hf _ (fun i j => m (.inr (.inr (g, i, j)))) i j]

theorem Pl.push_map (φ : R →+* R') {f : Mat n R → Mat k R} {f' : Mat n R' → Mat k R'} {e t η} {l : J' → R} (h : ∀ y, (f y).map φ = f' (y.map φ)) :
    (P.push f e t l η).map φ = (P.map φ).push f' e (φ ∘ t) (φ ∘ l) fun v => φ ∘ η v := by
  simp [push, map, Sol.map, Loc.map, Par.map, El.map, h, Function.comp_def, Pi.zero_def]

theorem Pl.plain_mem {P : Sol D.K n R} {l : J → R} (m : ∀ a, P.co a ∈ I) (hl : ∀ a, l a ∈ I) : ∀ a, (plain P l).co a ∈ I := by
  refine push_mem ?_ (fun _ => id) (fun j => m (.loc (.t j))) hl fun v i => m (.η v i)
  rintro (a | a | ⟨g, i, j⟩)
  · exact m a
  · exact hl a
  simp only [co, Sum.elim_inr]; split_ifs with h
  exacts [m (.x ⟨g, h⟩ (.y i j)), by simp]

theorem Pl.plain_map (φ : R →+* R') (P : Sol D.K n R) (l : J → R) : (plain P l).map φ = plain (P.map φ) (φ ∘ l) := by
  refine (push_map φ (f' := id) fun _ => rfl).trans (congrArg (Pl.mk _ _) (funext fun g => ?_))
  simp only [Function.comp_apply, id, map_r]; split_ifs <;> simp

theorem Pl.sub_map (φ : R →+* R') (_ : IsLocalHom φ) (P : Pl D Empty n R) : (P.sub c k).map φ = (P.map φ).sub c k :=
  congrArg (Pl.mk · _ _) (Summands₂.sub_map φ P.toSol)

theorem Pl.sub_mem [IsLocalRing R] {P : Pl D Empty n R} (m : ∀ a, P.co a ∈ maximalIdeal R) (h : c + k ≤ n) : ∀ a, (P.sub c k).co a ∈ maximalIdeal R := by
  rintro (a | ⟨⟨⟩⟩ | ⟨g, i, j⟩)
  · exact Summands₂.sub_mem (fun a => m (.inl a)) h a
  · show (Summands₂.sm c k (P.r g) - 1) i j ∈ _
    rw [← Summands₂.submatrix_block_one h]; exact m (.inr (.inr (g, sh c i, sh c j)))

variable [Fintype J] [Fintype J']

theorem Pl.toChain_map (φ : R →+* R') (P : Pl D J n R) : (P.toChain d).map φ = (P.map φ).toChain d := by
  rw [toChain, push_map φ fun _ => map_scale φ, Subsingleton.elim (φ ∘ Empty.elim) Empty.elim]; rfl

theorem Pl.toChain_mem (ok : d.Ok) (m : ∀ a, P.co a ∈ I) : ∀ a, (P.toChain d).co a ∈ I := by
  refine push_mem m (fun y h i j => ?_) (fun j => m (.inl (.loc (.t j)))) nofun fun v i => m (.inl (.η v i))
  rw [show scale d P.l y - 1 = scaleLin d P.l (y - 1) by rw [map_sub]; simp [ok.scale_one]]
  exact I.mul_mem_left _ (h i j)

theorem IsPlainSolution.push (s : IsPlainSolution d H Λ S P) {d' : Exp J' k} (ok : d.Ok) (ok' : d'.Ok) (u : P.Units d) (f : Mat n R →ₗ[R] Mat k R) (e) {t l} {η : TamePrime D.K → Fin (k + 1) → R}
    (one : f 1 = 1) (mul : ∀ x y, f (scaledMul d P.t P.l x y) = scaledMul d' t l (f x) (f y)) (tr : ∀ g ∈ H, g ∉ D.E.E → ∀ y, (f y)ᵀ = f yᵀ)
    (chart : ∀ v : TamePrime D.K, f (P.r (tau v.1)) = 1 + ∑ i, η v i • (scaledMul d' t l (f (P.r (frob v.1)) - 1))^[i] 1) (zero : ∀ v, P.η v = 0 → η v = 0) :
    IsPlainSolution d' H Λ S (P.push f e t l η) := by
  have st {g y} (m : g ∈ H) (u : IsScaledMulUnit d P.t P.l y) : f (star D d P.t P.l g y) = star D d' t l g (f y) :=
    if a : g ∈ D.E.E then by simp only [star_of_mem a] else (ok'.star_eq a (by rw [tr g m a, ← mul, ok.mul_star a u, one])).symm
  have co {T : Type} [TopologicalSpace T] (y : T → Mat n R) (c : ∀ i j, IsCont Λ (y · i j)) (i j) : IsCont Λ fun t => f (y t) i j :=
    (show IsCont Λ y from IsCont.pi fun i => .pi (c i)).map ((Matrix.entryLinearMap R R i j ∘ₗ f).restrictScalars Λ)
  exact {
    δ_mul v g h _ := s.δ_mul v g h _, δ_cont v _ := s.δ_cont v _, δ_tors v g _ := s.δ_tors v g _, c_e _ _ := rfl
    c_one v := (congrArg f (s.c_one v)).trans one
    c_mul v g h := (congrArg f (s.c_mul v g h)).trans (mul ..)
    c_cont v := co (fun g => (P.c v g).y) (s.c_cont v)
    link v m g h a := ⟨(congrArg f (s.link v m g h a).1).trans (st m (u.c _ h)), congrArg (· ∘ e) (s.link v m g h a).2⟩
    junk g m := (congrArg f (s.junk g m)).trans one
    mul g a h b := by simpa only [mul, st a (u.r h)] using! congrArg f (s.mul g a h b)
    cont := co (fun g : H => P.r g) s.cont, x g := congrArg (fun x : El n R => El.mk (f x.y) 0) (s.x g), unr g m := (congrArg f (s.unr g m)).trans one
    chart, η_zero v m := zero v (s.η_zero v m), j_e _ := rfl
    frame v g := by simpa only [mul] using! congrArg f (s.frame v g)
    j_link v m := by simpa only [mul, st m (u.j _)] using! congrArg f (s.j_link v m) }

theorem IsPlainSolution.toChain (s : IsPlainSolution d H Λ S P) (ok : d.Ok) (u : P.Units d) (tr : ∀ g ∈ H, g ∉ D.E.E → ∀ a i k, d a i k = d a k i) : IsPlainSolution 0 H Λ S (P.toChain d) := by
  have pow (y i) : scale d P.l ((scaledMul d P.t P.l y)^[i] 1) = (triangularAlgebraMul P.t (scaleLin d P.l y))^[i] 1 := by
    induction i <;> simp [-Function.iterate_succ, Function.iterate_succ_apply', ok.scale_one, ok.scale_mul, *]
  refine s.push ok isAssociativeExponents_zero u (scaleLin d P.l) id ok.scale_one (by simp [ok.scale_mul, dmul_zero_exp_eq_omul]) (fun g a b y => ?_) (fun v => ?_) fun _ => id
  · ext i j; simp [scale, tr g a b _ i j]
  · simp only [s.chart, map_add, map_sum, map_smul]
    simp only [scaleLin_apply, pow, ↓map_sub, ok.scale_one, dmul_zero_exp_eq_omul]

theorem IsPlainSolution.sub {P : Pl D Empty n R} (s : IsPlainSolution 0 H Λ S P) (u : P.Units 0) (h : c + k ≤ n) (z : Summands₂.Ends c k P.t) : IsPlainSolution 0 H Λ S (P.sub c k) := by
  have el {g : El n R} (e : g.e = 0) : submatrixElement c k P.t g = ⟨Summands₂.sm c k g.y, 0⟩ := El.ext rfl (by ext; simp [submatrixElement, blockParameter₂, e])
  rw [show P.sub c k = P.push (Summands₂.sm c k) (sh c) (blockParameter₂ c k P.t) P.l (P.sub c k).η from
    Pl.ext rfl rfl rfl (funext₂ fun v g => el (s.c_e v g)) (funext fun g => el (congrArg El.e (s.x g))) rfl (funext fun v => el (s.j_e v)) rfl rfl]
  refine s.push isAssociativeExponents_zero isAssociativeExponents_zero u ⟨⟨Summands₂.sm c k, fun _ _ => rfl⟩, fun _ _ => rfl⟩ _ (Summands₂.submatrix_block_one h) ?_ (fun _ _ _ _ => rfl) (fun v => ?_) fun v e => ?_
  · simp only [dmul_zero_exp_eq_omul]; exact Summands₂.sm_omul_of_ends h z
  · simp only [s.chart, Pl.mul, dmul_zero_exp_eq_omul, iterate_omul_one_eq_opow, Pl.sub, Sol.sub, s.x]; exact z.chart h _ _
  · ext; simp [Pl.sub, Sol.sub, e, poly]

theorem IsPlainSolution.of_sol (ok : d.Ok) {P : Sol D.K n R} {l} (chr : ∀ v i, RankInduction₂.IsChar (P.δ v · i)) (c_one : ∀ v, (P.c v 1).y = 1)
    (c_mul : ∀ v g h, (P.c v (g * h)).y = scaledMul d P.t l (P.c v g).y (P.c v h).y) (c_cont : ∀ v i k, IsCont R fun g => (P.c v g).y i k)
    (one : (P.x 1).y = 1) (mul : ∀ g h, (P.x (g * h)).y = scaledMul d P.t l (P.x g).y (P.x h).y) (cont : ∀ i k, IsCont R fun g => (P.x g).y i k)
    (unr : ∀ g ∈ inertiaOff D.K.G S.set, (P.x g).y = 1) (chart : ∀ v : TamePrime D.K, (P.x (tau v.1)).y = 1 + ∑ i, P.η v i • (scaledMul d P.t l ((P.x (frob v.1)).y - 1))^[i] 1)
    (η_zero : ∀ v : TamePrime D.K, v.1 ∉ S.primes → P.η v = 0) (frame : ∀ (v : WildPrime D.K) (g : Dec v.1), scaledMul d P.t l (P.x g).y (P.j v).y = scaledMul d P.t l (P.j v).y (P.c v g).y) :
    IsPlainSolution d D.K.G R S (plain P l) := by
  have r (g : D.K.G) : (plain P l).r g = (P.x g).y := dif_pos g.2
  have r1 : (plain P l).r 1 = 1 := (r 1).trans one
  have ca {v} (m : carry D v ∈ D.K.G) : carry D v = 1 := if_pos (base_eq_of_carry m)
  refine ⟨⟨fun v g h i => (chr v i).mul g h, fun v i => (chr v i).cont, fun v g i => (chr v i).tors g, fun _ _ => rfl, c_one, c_mul, c_cont, fun v m => ?_⟩,
    ?_, fun g a h b => ?_, by simpa only [r] using cont, fun g => by rw [r]; rfl, by simpa only [r] using unr, by simpa only [r] using! chart, η_zero, fun _ => rfl,
    by simpa only [r] using! frame, fun v m => by rw [ca m, r1, Pl.mul, ok.one_mul, star_of_mem (one_mem _), base_eq_of_carry m]⟩
  · have u := (carry_spec v).1
    have e := base_eq_of_carry m
    generalize base D v = w at *
    subst e
    intro g h e
    obtain rfl : g = h := by simpa [ca m] using e
    exact ⟨(star_of_mem (D.K.le m)).symm, by rw [if_pos u]⟩
  · rintro g (m | rfl | rfl)
    exacts [dif_neg m, r1, dif_neg fun m => D.E.complex 1 (by simpa using D.K.le m)]
  · rw [star_of_mem (D.K.le a), r ⟨g, a⟩, r ⟨h, b⟩]
    exact (r (⟨g, a⟩ * ⟨h, b⟩)).trans (mul ..)

theorem IsPlainSolution.toK (s : IsPlainSolution d H R S P) (ok : d.Ok) (le : D.K.G ≤ H) : IsPlainSolution d D.K.G R S P.toK := by
  refine of_sol ok (fun v i => ⟨(s.δ_mul v · · i), s.δ_cont v i, (s.δ_tors v · i)⟩) s.c_one s.c_mul s.c_cont ?_ ?_ ?_ ?_ ?_ s.η_zero ?_ <;> simp only [s.x]
  exacts [s.junk 1 (by simp), s.mul_K le, s.cont_K le, s.unr, s.chart, s.frame]

theorem IsPlainSolution.of_isSol {P : Sol D.K n R} (s : IsSol S P) (l : J → R) : IsPlainSolution 0 D.K.G R S (plain P l) := by
  have co {G : Type} [Group G] [TopologicalSpace G] {x : G → El n R} (h : RankInduction₂.IsHom P.t x) (i k) : IsCont R fun g => (x g).y i k :=
    ((h.cont (.y i k)).add (.const ((1 : Mat n R) i k))).congr fun _ => sub_add_cancel ..
  refine of_sol isAssociativeExponents_zero s.chr (fun v => congrArg El.y (s.comp v).one) ?_ (fun v => co (s.comp v)) (congrArg El.y s.rep.one) ?_ (co s.rep)
    (fun g m => congrArg El.y (s.unr g m)) ?_ s.η_zero ?_ <;> simp only [dmul_zero_exp_eq_omul, iterate_omul_one_eq_opow]
  exacts [fun v g h => congrArg El.y ((s.comp v).mul g h), fun g h => congrArg El.y (s.rep.mul g h), s.chart, fun v g => congrArg El.y (s.frame v g)]

end ArtinAllFields.EF.LocalAtP
