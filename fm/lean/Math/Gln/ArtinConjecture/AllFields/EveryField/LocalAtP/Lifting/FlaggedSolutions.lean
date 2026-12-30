import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.Monodromy.AmpleLevels
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.JetLifting
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
open RankInduction₂.Rep (Gens)
variable {p m n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {R : Type} [CommRing R] [IsCNL R]

theorem gens_mem {G : Type} [Group G] [TopologicalSpace G] {s : Set G} (h : Gens p s) (hp : (p : R) ∈ maximalIdeal R) (J : Ideal R) {u : G → R} (c : IsCont R u)
    (z : ∀ g ∈ s, u g ∈ J) (mul : ∀ g k, ∃ a b, residue R a = 1 ∧ residue R b = 1 ∧ ∃ r ∈ J, u (g * k) = a * u g + b * u k + r) (g) : u g ∈ J := by
  have key (N : ℕ) : ∀ g, u g ∈ J ⊔ maximalIdeal R ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      let π := Ideal.Quotient.mk (J ⊔ maximalIdeal R ^ (N + 1))
      have j {r} (m : r ∈ J) : π r = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left m)
      have sm {a} (m : a ∈ maximalIdeal R) (g) : π (a * u g) = 0 := by
        have := Ideal.mul_mem_mul m (ih g)
        rw [Ideal.mul_sup, ← pow_succ'] at this
        exact Ideal.Quotient.eq_zero_iff_mem.2 (SetLike.le_def.1 (sup_le_sup_right (Ideal.mul_le_inf.trans inf_le_right) _) this)
      have one {a} (e : residue R a = 1) (g) : π (a * u g) = π (u g) := by
        rw [← sub_eq_zero, ← map_sub, ← sub_one_mul]; exact sm (Ideal.Quotient.eq.1 e) g
      have k {V : Type} [AddCommGroup V] (t : ∀ x : V, p • x = 0) (v : G → V) (c : IsLocallyConstant v) (z : ∀ g ∈ s, v g = 0)
          (m : ∀ g k, v (g * k) = v g + v k) (g) : v g = 0 :=
        have := AddCommGroup.zmodModule t
        have k {V : Type} [AddCommGroup V] [Module (ZMod p) V] (v : V) := Module.forall_dual_apply_eq_zero_iff (ZMod p) v
        (k (v g)).1 fun l => h (l ∘ v) (by simp [m]) (c.comp l).continuous (fun g a => by simp [z g a]) g
      let v (g) : (nsmulAddMonoidHom (α := R ⧸ J ⊔ maximalIdeal R ^ (N + 1)) p).ker := ⟨π (u g), by simpa using sm hp g⟩
      refine fun g => Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val (k ?_ v ?_ (fun g m => Subtype.ext (j (z g m))) (fun g k => Subtype.ext ?_) g))
      · exact fun x => Subtype.ext x.2
      · exact (IsLocallyConstant.iff_eventually_eq _).2 fun g => (isCont_self_iff.1 c (N + 1) g).mono fun _ m => Subtype.ext (Ideal.Quotient.eq.2 (Ideal.mem_sup_right m))
      · obtain ⟨a, b, ha, hb, r, m, e⟩ := mul g k
        show π _ = π _ + π _
        rw [e, map_add, map_add, one ha, one hb, j m, add_zero]
  refine (Submodule.Quotient.mk_eq_zero J).1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J) _ (maximalIdeal.isMaximal R).ne_top).le
    ((Submodule.mem_iInf _).2 fun N => ?_))
  rw [← J.range_mkQ, ← Submodule.map_top, ← Submodule.map_smul'']
  exact (Submodule.comap_map_mkQ J _).ge (x := u g) (by simpa using key N g)

variable (S) in
def dead : Set F.G := inertiaOff F.G S.set ∪ {g | ∃ v : WildPrime F, g ∈ Tors v.1}

variable (S) in
structure IsBasis (b : Fin m → F.G) : Prop where
  gens : Gens p (Set.range b ∪ dead S)
  ex : ∀ {R : Type} [CommRing R] [IsCNL R], (p : R) ∈ maximalIdeal R → ∀ z : Fin m → R, (∀ i, residue R (z i) = 1) →
    ∃ χ : F.G →* R, IsCont R χ ∧ (∀ g, residue R (χ g) = 1) ∧ (∀ g ∈ dead S, χ g = 1) ∧ ∀ i, χ (b i) = z i

theorem exists_char {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (e : G ≃ₜ* Multiplicative (Fin m → ℤ_[p])) (hp : (p : R) ∈ maximalIdeal R)
    (z : Fin m → R) (h : ∀ i, residue R (z i) = 1) : ∃ χ : G →* R, IsCont R χ ∧ (∀ g, residue R (χ g) = 1) ∧ ∀ i, χ (e.symm (.ofAdd (Pi.single i 1))) = z i := by
  have : PComplete p R := .of_mem _ hp
  obtain ⟨Φ, hΦ⟩ := Iwasawa.exists_coords (A := R) e
  obtain ⟨f, hf⟩ := exists_eval (R := R) (maximalIdeal R) (z · - 1) fun i => Ideal.Quotient.eq.1 (h i)
  let φ := f.comp Φ.toAlgHom
  have : IsLocalHom φ.toRingHom := .of_surjective _ fun c => ⟨_, φ.commutes c⟩
  have le : Iwasawa.adicIdeal G (maximalIdeal R) ≤ maximalIdeal _ := sup_le (Ideal.map_le_iff_le_comap.2 fun a m u => m (by simpa using u.map (Iwasawa.aug R G)))
    (Ideal.span_le.2 (by rintro _ ⟨g, -, rfl⟩ u; simpa using u.map (Iwasawa.aug R G)))
  refine ⟨φ.toMonoidHom.comp (Iwasawa.of R), IsCont.localHom (f := Iwasawa.of R) (isCont_self_iff.2 fun n g => ?_) φ.toRingHom, fun g => ?_, by simp [φ, hΦ, hf]⟩
  · obtain ⟨U, h⟩ := Iwasawa.adicCont_univChar (G := G) _ hp n
    filter_upwards [(U.isOpen.preimage (f := (g⁻¹ * ·)) (by fun_prop)).mem_nhds (x := g) (by simp [one_mem])] with x m
    simpa only [Iwasawa.coe_univChar, mul_sub_one, ← map_mul, mul_inv_cancel_left] using Ideal.mul_mem_left _ (Iwasawa.of R g) (Ideal.pow_right_mono le n (h _ m))
  · simpa [sub_eq_zero] using (residue_eq_zero_iff _).2 (map_nonunit φ.toRingHom _ (le (Iwasawa.of_sub_one_mem_adicIdeal _ g)))

theorem hom_eq_zero (f : (Fin m → ℤ_[p]) →+ ZMod p) (h : ∀ i, f (Pi.single i 1) = 0) : f = 0 := AddMonoidHom.functions_ext _ _ _ fun i a => by
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 a)
  rw [show a = a.appr 1 • 1 + p • c by simp only [nsmul_eq_mul]; linear_combination e]
  simp only [Pi.single_add, Pi.single_smul', map_add, map_nsmul, h]; simp

theorem exists_basis (h : S.Ample) (deep : S.IsDeep) : ∃ (m : ℕ) (b : Fin m → F.G), IsBasis S b := by
  obtain ⟨m, q, s, qs, tor⟩ := IsFiniteZpModule.exists_torus (G := S.LevelClassGroup)
  refine ⟨m, fun i => S.out (s (.ofAdd (Pi.single i 1))), fun u add c z g => ?_, fun hp z r => ?_⟩
  · obtain ⟨η, hη, e⟩ := h.exists_lift (S.mem_homs_zmod.2 ⟨add, c, fun w a g b => z g (.inr (.inl ⟨w, a, b⟩))⟩) fun w a d g b o => by
      let γ : F.G := ⟨_, F.mover_mem w⟩
      have o := (Cl.conj (L := w.D ⊓ F.G) (K := (F.prime w).D) (S := .univ) (T := .univ) (F.mover w) (fun _ => Fld.Lev.mover_conj_mem.2) fun _ => id).toMonoidHom.isOfFinOrder o
      erw [Cl.conj_cl] at o; swap; exact ⟨b, g.2⟩
      simpa [add γ g, z (γ * g * γ⁻¹) (.inr (.inr ⟨⟨F.prime w, mem_wildLev.1 ((wildLev F).prime_mem_primes.2 ((deep w a).resolve_right d))⟩,
        (Fld.Lev.mover_conj_mem.2 ⟨b, g.2⟩).1, o⟩))] using add (γ * g * γ⁻¹) γ
    obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hη
    have e (g) : u g = PadicInt.toZMod (f (S.toCl g)).toAdd := by rw [← hf, ← e]; rfl
    have k (c) : f c = f (s (q c)) := div_eq_one.1 (map_div f _ _ ▸ (f.isOfFinOrder ((tor (c / s (q c))).2 (by simp [qs]))).eq_one')
    rw [e, k]
    exact DFunLike.congr_fun (hom_eq_zero (.mk' (fun x => PadicInt.toZMod (f (s (.ofAdd x))).toAdd) (by simp)) fun i => by simpa [e] using z _ (.inl ⟨i, rfl⟩)) (q _).toAdd
  obtain ⟨χ, c, r, e⟩ := exists_char (.refl (Multiplicative (Fin m → ℤ_[p]))) hp z r
  refine ⟨χ.comp (q.comp S.toCl).toMonoidHom, c.comp (q.comp S.toCl).continuous, fun _ => r _, fun g d => (congrArg χ ((tor (S.toCl g)).1 ?_)).trans χ.map_one,
    fun i => (congrArg χ (by simp [qs] : q (S.toCl _) = .ofAdd (Pi.single i 1))).trans (e i)⟩
  obtain ⟨w, a, b⟩ | ⟨v, a, o⟩ := d
  · rw [show S.toCl g = 1 from toCl_inertia a b]; exact .one
  · have o := (Cl.map (L := v.1.D) inf_le_right S.set.subset_univ).toMonoidHom.isOfFinOrder o
    erw [Cl.map_cl, cl_coe] at o
    exacts [o, ⟨a, g.2⟩]

variable {t : Fin n → R} {x : El n R}

theorem res_iff : x.map (residue R) = 1 ↔ ∀ a : ElementCoordinate n, a.val x ∈ maximalIdeal R := by simp only [RankInduction₂.Rep.eq_one, RankInduction₂.Rep.val_map, residue_eq_zero_iff]

theorem unit_of_res (h : x.map (residue R) = 1) : IsUnit (TriangularMonoid.of t x) := (TriangularMonoid.isUnit_iff t).2
  ⟨.of_map (residue R) _ (by simp [(residue R).map_det, map_toMat, show x.y.map (residue R) = 1 from congrArg El.y h]), fun j => .of_map (residue R) _ (by simp [RankInduction₂.Rep.map_a, h])⟩

theorem IsBasis.unique {b : Fin m → F.G} (h : IsBasis S b) (hp : (p : R) ∈ maximalIdeal R) {P Q : Sol F n R} (sP : IsSol S P) (sQ : IsSol S Q)
    (mem : ∀ a, P.co a ∈ maximalIdeal R) (t : Q.t = P.t) (j : Q.j = P.j) (y : ∀ g, (Q.x g).y = (P.x g).y) (e : ∀ i j, (Q.x (b i)).e j = (P.x (b i)).e j)
    (c : ∀ (v : WildPrime F) (g : Dec v.1), ↑g ∈ Tors v.1 → Q.c v g = P.c v g) : Q.x = P.x ∧ Q.c = P.c := by
  have fr (v : WildPrime F) (g : Dec v.1) : Q.x g = P.x g ↔ Q.c v g = P.c v g := by
    have u : IsUnit (TriangularMonoid.of P.t (P.j v)) := unit_of_res (res_iff.2 fun a => mem (.j v a))
    have q := sQ.frame v g
    rw [t, j] at q
    rw [← (TriangularMonoid.of P.t).apply_eq_iff_eq, ← u.mul_left_inj, ← TriangularMonoid.of_groupMul, ← TriangularMonoid.of_groupMul, q, sP.frame]
    exact u.mul_right_inj
  suffices k : ∀ g, Q.x g = P.x g from ⟨funext k, funext₂ fun v g => (fr v g).1 (k g)⟩
  have ry (g) : (P.x g).y.map (residue R) = 1 := congrArg El.y (res_iff.2 fun a => mem (.x g a))
  have rt (j) : residue R (P.t j) = 0 := (residue_eq_zero_iff _).2 (mem (.loc (.t j)))
  refine fun g => El.ext (y g) (funext fun j => sub_eq_zero.1 (gens_mem h.gens hp ⊥ (u := fun g => (Q.x g).e j - (P.x g).e j)
    ((sQ.rep.cont (.e j)).sub (sP.rep.cont (.e j))) ?_ (fun g k => ⟨(Q.x k).a P.t j, (P.x g).a P.t j, ?_, ?_, 0, rfl, ?_⟩) g))
  · rintro g (⟨i, rfl⟩ | m | ⟨v, m⟩)
    exacts [by simp [e], by simp [sP.unr g m, sQ.unr g m], by simp [(fr v ⟨g, m.1⟩).2 (c v _ m)]]
  iterate 2 simp [El.a, map_minor, y, ry, rt]
  simp only [sP.rep.mul, sQ.rep.mul, groupLaw₂, El.a, t, y]; ring

theorem IsBasis.exists_sol [IsDomain R] {D : Setting p} {S : D.K.Lev} {b : Fin m → D.K.G} (h : IsBasis S b) (hp : (p : R) ∈ maximalIdeal R) {P : Pl D Empty n R}
    (s : IsPlainSolution 0 D.K.G R S P) (mem : ∀ a, P.co a ∈ maximalIdeal R) (ne : ∀ j, P.t j ≠ 0) (tri : ∀ v g, (P.c v g).y ∈ Gal.tri n R (up v.1))
    (chr : ∀ v g i, (P.c v g).y i i = P.δ v g i) (z : Fin m ⊕ WildPrime D.K → Fin n → R) (hz : ∀ i j, z i j ∈ maximalIdeal R) :
    ∃ Q : Sol D.K n R, IsSol S Q ∧ (∀ a, Q.co a ∈ maximalIdeal R) ∧ plain Q Empty.elim = P ∧ (∀ (v : WildPrime D.K) (g : Dec v.1), ↑g ∈ Tors v.1 → (Q.c v g).e = 0) ∧
      ∀ i, (Sum.elim (Q.x ∘ b) Q.j i).e = z i := by
  have res {y : Mat n R} {e : Fin n → R} (a : ∀ i k, (y - 1) i k ∈ maximalIdeal R) (b : ∀ j, e j ∈ maximalIdeal R) : El.map (residue R) ⟨y, e⟩ = 1 :=
    res_iff.2 fun | .y i k => a i k | .e j => b j
  have ry (g) : (P.r g).map (residue R) = 1 := congrArg El.y (res (y := P.r g) (e := 0) (fun i k => mem (.inr (.inr (g, i, k)))) fun _ => zero_mem _)
  have rt (j) : residue R (P.t j) = 0 := (residue_eq_zero_iff _).2 (mem (.inl (.loc (.t j))))
  let J (v) : El n R := ⟨(P.j v).y, z (.inr v)⟩
  have rJ (v) : (J v).map (residue R) = 1 := res (fun i k => mem (.inl (.j v (.y i k)))) (hz _)
  have mul := s.mul_K le_rfl; have fr := s.frame; have cm := s.c_mul
  simp only [Pl.mul, dmul_zero_exp_eq_omul] at mul fr cm
  choose a ca ra da ba using fun j => h.ex hp (fun i => El.a P.t ⟨P.r (b i), z (.inl i)⟩ j) (by simp [El.a, map_minor, ry, rt])
  have cmin {G : Type} [TopologicalSpace G] {y : G → Mat n R} (c : ∀ i k, IsCont R (y · i k)) (j) : IsCont R fun g => minor P.t j (y g) :=
    IsCont.det fun i l => (IsCont.const (wt P.t i l)).mul (c i l)
  have loc (v : WildPrime D.K) (g : Dec v.1) (j) : P.t j ∣ minor P.t j (P.r g.1) - minor P.t j (P.c v g).y := by
    have e := congrArg (minor P.t j) (fr v g)
    simp only [minor_algebraMul_eq_mul_add_defect] at e
    have u : IsUnit (minor P.t j (P.j v).y) := .of_map (residue R) _ (by simp [map_minor, show (P.j v).y.map (residue R) = 1 from congrArg El.y (rJ v)])
    exact u.dvd_mul_left.1 ⟨defect P.t j (P.j v).y (P.c v g).y - defect P.t j (P.r g.1) (P.j v).y, by linear_combination e⟩
  have one (v : WildPrime D.K) (g : Dec v.1) (m : ↑g ∈ Tors v.1) (j) : minor P.t j (P.c v g).y = 1 := by simp [minor_tri _ (tri v g), chr, s.δ_tors v g _ m]
  have dv (g : D.K.G) (j) : P.t j ∣ minor P.t j (P.r g) - a j g := by
    refine Ideal.mem_span_singleton.1 (gens_mem h.gens hp _ ((cmin (y := fun g => P.r g.1) (s.cont_K le_rfl) j).sub (ca j)) ?_ (fun g k =>
      ⟨minor P.t j (P.r k), a j g, by simp [map_minor, ry], ra j g, _, Ideal.mem_span_singleton.2 (dvd_mul_right _ (defect P.t j (P.r g) (P.r k))),
        by rw [mul, minor_algebraMul_eq_mul_add_defect, map_mul]; ring⟩) g)
    rintro g (⟨i, rfl⟩ | m | ⟨v, m⟩) <;> rw [Ideal.mem_span_singleton]
    exacts [by simp [ba, El.a], by simp [s.unr g m, da j g (.inl m)], by simpa [one v ⟨g, m.1⟩ m, da j g (.inr ⟨v, m⟩)] using loc v ⟨g, m.1⟩ j]
  have lift {G : Type} [Group G] [TopologicalSpace G] (φ : G →* D.K.G) (cφ : Continuous φ) (y : G → Mat n R) (one : y 1 = 1) (mul : ∀ g k, y (g * k) = triangularAlgebraMul P.t (y g) (y k))
      (c : ∀ i k, IsCont R (y · i k)) (dv : ∀ g j, P.t j ∣ minor P.t j (y g) - a j (φ g)) :
      ∃ e : G → Fin n → R, RankInduction₂.IsHom P.t (fun g => ⟨y g, e g⟩) ∧ ∀ g j, El.a P.t ⟨y g, e g⟩ j = a j (φ g) := by
    choose e he using dv
    have k (g j) : El.a P.t ⟨y g, e g⟩ j = a j (φ g) := by simp [El.a, ← he]
    exact ⟨e, ⟨El.ext_a _ ne one (by simp [k]), fun _ _ => El.ext_a _ ne (mul ..) (by simp [k]), fun
      | .y i k => (c i k).sub (.const _)
      | .e j => .of_injective (.mulLeft R (P.t j)) (mul_right_injective₀ (ne j)) (((cmin c j).sub ((ca j).comp cφ)).congr (he · j))⟩, k⟩
  obtain ⟨e, hx, ax⟩ := lift (.id _) continuous_id (P.r ·.1) (s.junk 1 (by simp)) mul (s.cont_K le_rfl) dv
  choose f hc ac using fun v : WildPrime D.K => lift (Dec v.1).subtype continuous_subtype_val (fun g => (P.c v g).y) (s.c_one v) (cm v) (s.c_cont v)
    fun g j => by simpa using (dv g j).sub (loc v g j)
  let Q : Sol D.K n R := ⟨⟨P.toPar, P.t, fun v g => ⟨(P.c v g).y, f v g⟩⟩, fun g => ⟨P.r g, e g⟩, P.η, J⟩
  have sol : IsSol S Q := ⟨⟨fun v i => ⟨(s.δ_mul v · · i), s.δ_cont v i, (s.δ_tors v · i)⟩, hc, fun v g m =>
    ⟨by simp [Q, Matrix.det_eq_sign_charpoly_coeff, charpoly_tri _ (tri v g), chr, s.δ_tors v g _ m, Polynomial.coeff_zero_eq_eval_zero, ← mul_pow],
      fun j => (ac v g j).trans (da j _ (.inr ⟨v, m⟩))⟩⟩, hx, fun g m => El.ext_a _ ne (s.unr g m) (by simp [Q, ax, da _ g (.inl m)]),
    by simpa only [Pl.mul, dmul_zero_exp_eq_omul, iterate_omul_one_eq_opow] using! s.chart, s.η_zero, fun v g => El.ext_a _ ne (fr v g) (by simp [Q, ax, ac, mul_comm])⟩
  have tor (v : WildPrime D.K) (g : Dec v.1) (m : ↑g ∈ Tors v.1) : f v g = 0 := funext fun j => by simpa [Q, El.a, one v g m, ne] using (sol.tors v g m).2 j
  have eb (i) : e (b i) = z (.inl i) := funext fun j => by simpa [ba, El.a, ne] using ax (b i) j
  have rc (v : WildPrime D.K) (g : Dec v.1) : (Q.x g).map (residue R) = (Q.c v g).map (residue R) := by
    simpa only [Q, map_groupMul, rJ, groupMul_one, one_groupMul] using congrArg (El.map (residue R)) (sol.frame v g)
  have rx (g) : (Q.x g).map (residue R) = 1 := by
    refine res (fun i k => mem (.inr (.inr (g, i, k)))) fun j => gens_mem h.gens hp _ (u := (e · j)) (hx.cont (.e j)) ?_ (fun g k =>
      ⟨El.a P.t ⟨P.r k, e k⟩ j, minor P.t j (P.r g), by rw [ax, ra], by simp [map_minor, ry], defect P.t j (P.r g) (P.r k),
        (residue_eq_zero_iff _).1 (by simp only [map_defect, ry, defect_one]), (congrArg (·.e j) (hx.mul g k)).trans (by simp only [groupLaw₂, El.a]; ring)⟩) g
    rintro g (⟨i, rfl⟩ | m | ⟨v, m⟩)
    · rw [eb]; exact hz _ j
    · exact (res_iff (x := Q.x g)).1 (by rw [sol.unr g m, El.map_one]) (.e j)
    · exact res_iff.1 ((rc v ⟨g, m.1⟩).trans (res (fun i k => mem (.inl (.loc (.c v ⟨g, m.1⟩ (.y i k))))) (by simp [tor v ⟨g, m.1⟩ m]))) (.e j)
  refine ⟨Q, sol, ?_, Pl.ext rfl rfl rfl (funext₂ fun v g => El.ext rfl (s.c_e v g).symm) (funext fun g => (s.x g).symm) rfl (funext fun v => El.ext rfl (s.j_e v).symm)
    (Subsingleton.elim ..) (funext fun g => ?_), tor, Sum.rec eb fun _ => rfl⟩
  · rintro ((a | j | ⟨v, g, a⟩) | ⟨g, a⟩ | ⟨v, i⟩ | ⟨v, a⟩)
    exacts [mem (.inl (.loc (.par a))), mem (.inl (.loc (.t j))), res_iff.1 ((rc v g).symm.trans (rx g)) a, res_iff.1 (rx g) a, mem (.inl (.η v i)), res_iff.1 (rJ v) a]
  · by_cases m : g ∈ D.K.G
    exacts [dif_pos m, (dif_neg m).trans (s.junk g (.inl m)).symm]

end ArtinAllFields.EF.LocalAtP.JetLifting
