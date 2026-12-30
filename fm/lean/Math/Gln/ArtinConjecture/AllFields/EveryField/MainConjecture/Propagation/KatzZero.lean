import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.StageRings
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RankOne.DegreeZeroOperators
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.KatzOperator
open CategoryTheory Sh _root_.ArtinAllFields.Cx Ch Function
variable {p : ℕ} [hp : Fact p.Prime]

section
variable {R M G : Type} [CommRing R] [AddCommGroup M] [Module R M] [Group G] [Finite G]

abbrev H₀ {Y : ArtinAllFields.OperatorCalculus.Cx R} (T : Y ⟶ Y) : Module.End R (Y.homology 0) := (HomologicalComplex.homologyMap T 0).hom

theorem exists_top (Y : ArtinAllFields.OperatorCalculus.Cx R) (z : Y.d 0 1 = 0) : ∃ π : Y.X 0 →ₗ[R] Y.homology 0, Surjective π ∧ (∀ y, π (CyclicPatchedModules.dif Y (0 - 1) 0 y) = 0) ∧
    (∀ T y, H₀ T (π y) = π (T.f 0 y)) ∧ ∀ m : Y.X 0 →ₗ[R] M, (∀ y, m (CyclicPatchedModules.dif Y (0 - 1) 0 y) = 0) → ∃ m' : _ →ₗ[R] M, ∀ y, m' (π y) = m y := by
  let e := Y.isoHomologyι 0 1 (by simp) z
  let π := Y.pOpcycles 0 ≫ e.inv
  have a : Y.d (0 - 1) 0 ≫ π = 0 := by simp [π]
  have b (T : Y ⟶ Y) : π ≫ HomologicalComplex.homologyMap T 0 = T.f 0 ≫ π := by simp [π, e, ← cancel_mono (Y.homologyι 0)]
  refine ⟨π.hom, (ModuleCat.epi_iff_surjective π).1 inferInstance, fun y => congr($(a).hom y), fun T y => congr($(b T).hom y), fun m h => ?_⟩
  have c : π ≫ e.hom ≫ Y.descOpcycles (ModuleCat.ofHom m) (0 - 1) (by simp) (ModuleCat.hom_ext (LinearMap.ext h)) = ModuleCat.ofHom m := by simp [π]
  generalize e.hom ≫ _ = f at c
  exact ⟨f.hom, fun y => congr($(c).hom y)⟩

open Polynomial in
theorem fixed_of_unipotent {t : Module.End R M} {n : ℕ} (un : IsUnit (n : R)) (o : t ^ n = 1) {a : R} (nil : IsNilpotent (a - 1)) {z}
    (h : z ∈ Module.End.maxGenEigenspace (-(a • t)) (-1)) : t z = z := by
  let I : Ideal R[X] := ⟨⟨⟨{f | aeval t f z = 0}, by simp +contextual⟩, by simp⟩, by simp +contextual⟩
  obtain ⟨Q, _, q, e⟩ : ∃ (Q : Type) (_ : CommRing Q) (q : R[X] →+* Q), ∀ f, q f = 0 ↔ aeval t f z = 0 := ⟨_, _, Ideal.Quotient.mk I, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  obtain ⟨k, h⟩ := (Module.End.mem_maxGenEigenspace ..).1 h
  have h : IsNilpotent (q (-(a • X) + 1)) := ⟨k, by rw [← q.map_pow, e]; simpa using h⟩
  have h : q X - 1 ∈ nilradical Q := by
    convert (nilradical Q).sub_mem ((nilradical Q).neg_mem h) ((nilradical Q).mul_mem_right (q X) ((nil.map C).map q)) using 1
    simp only [smul_eq_C_mul, map_add, map_neg, map_mul, map_one, map_sub]; ring
  have u : IsUnit (∑ i ∈ Finset.range n, q X ^ i) := by
    simpa using IsNilpotent.isUnit_add_right_of_commute ((nilradical Q).sum_mem (t := .range n) fun i _ => Ideal.mem_of_dvd _ (sub_one_dvd_pow_sub_one _ i) h)
      ((un.map C).map q) (.all _ _)
  have := (e (X - 1)).1 (u.mul_right_eq_zero.1 (by rw [q.map_sub, q.map_one, geom_sum_mul, ← q.map_pow, ← q.map_one, ← q.map_sub, e]; simp [o]))
  simpa [sub_eq_zero] using this

theorem eq_zero_of_mass (ρ : G →* Module.End R M) (un : IsUnit (Nat.card G : R)) {𝔞 : Ideal R} (kill : 𝔞 ≤ Module.annihilator R M) {g₀ : M}
    (sp : ∀ z, z ∈ Submodule.span R (.range (ρ · g₀))) (m : M →ₗ[R] R ⧸ 𝔞) (one : ∃ z, m z = 1) (inv : ∀ g z, m (ρ g z) = m z) {z} (fix : ∀ g, ρ g z = z) (h : m z = 0) : z = 0 := by
  have := Fintype.ofFinite G
  have k (z : M) : ∃ r : R, r • (∑ g, ρ g g₀, m g₀) = (∑ g, ρ g).prod m z := by
    refine Submodule.mem_span_singleton.1 ((Submodule.span_le (p := .comap ((∑ g, ρ g).prod m) (.span R {(∑ g, ρ g g₀, m g₀)}))).2 (Set.range_subset_iff.2 fun g => Submodule.subset_span ?_) (sp z))
    simpa [inv] using Equiv.sum_comp (Equiv.mulRight g) (ρ · g₀)
  obtain ⟨y, one⟩ := one
  obtain ⟨s, a⟩ := k y
  obtain ⟨r, b⟩ := k z
  have a : s • m g₀ = 1 := congr($(a).2).trans one
  have c : r • m g₀ = 0 := congr($(b).2).trans h
  have : r ∈ 𝔞 := by rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.algebraMap_eq, Algebra.algebraMap_eq_smul_one, ← a, smul_comm, c, smul_zero]
  rw [← un.smul_eq_zero, Nat.cast_smul_eq_nsmul]
  simpa [fix, Module.mem_annihilator.1 (kill this)] using congr($(b).1).symm

open ArtinAllFields.Zeta (latOne zetaOne)
open ArtinAllFields.Zeta.RankOneChains
open scoped ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients
variable {K : Type} [Field K] [NumberField K] [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K)) (χ ψ : (Af K)ˣ →* Rˣ)

def RankOneIdeal : Ideal R := .span {r | ∃ u, IsSUnit S (princ u) ∧ (χ (part S (princ u)) : R) - 1 = r}

variable (p) in
structure IsGlob : Prop where
  ok : Ok p S χ
  pic : ∀ x, ∃ y u, IsSUnit S (x / y ^ p / princ u)
  cls : IsClassFn S ψ
  nil : ∀ x, IsNilpotent ((ψ x : R) - 1)
  eq : ∀ x, (χ (part S x) - ψ (part S x) : R) ∈ RankOneIdeal S χ

variable {S χ ψ}

def shift (v : Pl K) : GA K 1 := Cx.diag fun _ => (unif v)⁻¹

theorem cls_shift (lev : IsLev p S) {v} (hv : v ∉ S) : part Sᶜ (X.cls (shift v)⁻¹) = unif v := by
  rw [shift, ← Lc.cls_part, ← map_inv, Lc.part_diag, BorelIwasawa.cls_tri X (t := fun _ => unif v) fun i j _ => ?_, Fin.prod_univ_one]
  have : v ∉ X.P := fun m => hv (lev.wild (X.nonempty.2.1 m))
  rw [Lc.nat_diag]
  exact congrArg (fun t => (Cx.diag t).val i j) (funext fun _ => Lc.idele_ext fun u => by by_cases e : u = v <;> simp [unif, Lc.mix_eq, e, hv, this])

theorem pic_ind (lev : IsLev p S) {P : Pic X S → Prop} (one : P 1) (mul : ∀ a b, P a → P b → P (a * b)) (h : ∀ v ∉ S, P (shift v)) (c) : P c := by
  have := finite_pic X S
  let N : Submonoid (Pic X S) := ⟨⟨{c | P c}, mul _ _⟩, one⟩
  let H : Subgroup (Pic X S) := ⟨N, fun {a} h => (Submonoid.powers_le (P := N)).2 h (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers a)))⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective.comp ArtinAllFields.Zeta.RankOneMeasure.scl_surjective c
  refine ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.mem_of_unif (S := S) ((H.comap (QuotientGroup.mk' _)).comap ArtinAllFields.Zeta.RankOneMeasure.scale₃) (fun x u => ?_) (fun v hv => (Subgroup.inv_mem_iff _).1 ?_) x
  · exact (congrArg P ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ((ArtinAllFields.Zeta.RankOneMeasure.mem_latOne lev).2 u)))).mpr one
  have e := ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.diag_det (ArtinAllFields.Zeta.RankOneMeasure.scale₃ (unif v)⁻¹)
  rw [ArtinAllFields.Zeta.RankOneMeasure.det_scalar₂] at e
  rw [Subgroup.mem_comap, ← e]; exact h v hv

theorem IsGlob.isUnit (g : IsGlob p S χ ψ) : IsUnit (Nat.card (Pic X S) : R) := by
  have := finite_pic X S
  have s : Surjective fun c : Pic X S => c ^ p := QuotientGroup.forall_mk.2 fun a => by
    obtain ⟨y, u, h⟩ := g.pic (X.cls a)
    obtain ⟨b, rfl⟩ : ∃ b : GA K 1, X.cls b = y := ⟨_, (BorelIwasawa.cls_tri X (t := fun _ => y) fun _ _ _ => rfl).trans (Fin.prod_univ_one _)⟩
    obtain ⟨γ, rfl⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 1) u
    rw [← X.cls_emb, ← X.cls.map_pow, ← X.cls.map_div, ← X.cls.map_div, ← ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.mem_latOne X g.ok.lev] at h
    have := Subgroup.mul_mem_sup h (show X.emb γ ∈ X.emb.range from ⟨γ, rfl⟩)
    rw [div_mul_cancel] at this
    exact ⟨b, (QuotientGroup.eq_iff_div_mem.2 this).symm⟩
  refine .natCast_of_isNilpotent_of_coprime g.ok.nil (hp.1.coprime_iff_not_dvd.2 fun d => ?_)
  obtain ⟨c, o⟩ := exists_prime_orderOf_dvd_card' p d
  obtain ⟨e, ne⟩ := orderOf_eq_prime_iff.1 o
  exact ne (Finite.injective_iff_surjective.2 s (e.trans (one_pow p).symm))

theorem IsGlob.eq_zero (g : IsGlob p S χ ψ) (π : (X.one S χ).Ch →ₗ[R] M) (πd : ∀ x, π (d x) = 0) (t : GA K 1 → Module.End R M) (ht : ∀ a x, t a (π x) = π (tr X S χ a x))
    (sp : ∀ z, z ∈ Submodule.span R (.range fun a => π (gen X S χ a [default]))) (m : M →ₗ[R] R ⧸ RankOneIdeal S χ) (one : ∃ z, m z = 1)
    (mh : ∀ v ∉ S, ∀ z, m (t (shift v) z) = (ψ (unif v) : R) • m z) {z} (hz : ∀ v ∉ S, z ∈ Module.End.maxGenEigenspace (-t (shift v)) (-1)) (h : m z = 0) : z = 0 := by
  have := finite_pic X S
  obtain ⟨e, he⟩ : ∃ e : GA K 1 → M, ∀ a v, π (gen X S χ a [v]) = e a :=
    ⟨fun a => π (gen X S χ a [default]), fun a v => by simpa [d_gen X g.ok, ArtinSoluble.Z.K.cob_cons, sub_eq_zero] using πd (gen X S χ a [default, v])⟩
  simp only [he] at sp
  have ext {f f' : Module.End R M} (h : ∀ a, f (e a) = f' (e a)) : f = f' := LinearMap.ext_on_range (Submodule.eq_top_iff'.2 sp) h
  have te (a b) : t a (e b) = e (a⁻¹ * b) := by rw [← he b default, ht, tr_gen X g.ok, he]
  have mv {γ : GeneralLinearOver K 1} {a b} (h : b⁻¹ * (X.emb γ * a) ∈ latOne p S) : (χ (part S (princ γ.det)) : R) • e b = e a := by
    rw [← he a default, ← gen_move X g.ok h, π.map_smul, List.map_singleton, he]
  have lat {a} (h : a ∈ latOne p S) : t a = 1 := ext fun b => by rw [← he b default, ht, ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.tr_lat X g.ok h]; rfl
  have kill : RankOneIdeal S χ ≤ Module.annihilator R M := Ideal.span_le.2 <| by
    rintro _ ⟨u, h, rfl⟩
    obtain ⟨γ, rfl⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 1) u
    have := ext (f := (χ (part S (princ γ.det)) : R) • 1) (f' := 1) fun a => mv (by rwa [mul_comm _ a, inv_mul_cancel_left, ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.mem_latOne X g.ok.lev, X.cls_emb])
    exact Module.mem_annihilator.2 fun z => by rw [sub_smul, one_smul, sub_eq_zero]; exact congr($this z)
  obtain ⟨w, hw⟩ : ∃ w : GA K 1 →* Rˣ, ∀ a, w a = ψ (part Sᶜ (X.cls a)) := ⟨(ψ.comp (part Sᶜ)).comp X.cls, fun _ => rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Pic X S →* Module.End R M, ∀ a : GA K 1, ρ a = (w a : R) • t a := by
    refine ⟨QuotientGroup.lift _ ⟨⟨fun a => (w a : R) • t a, by rw [w.map_one, lat (one_mem _), Units.val_one, one_smul]⟩, fun a b => ext fun c => ?_⟩
      (sup_le (fun a h => (?_ : (w a : R) • t a = 1)) fun a h => (?_ : (w a : R) • t a = 1)), fun _ => rfl⟩
    · simp only [smul_mul_smul_comm, w.map_mul, Units.val_mul, LinearMap.smul_apply, Module.End.mul_apply, te, mul_inv, mul_assoc]
    · have := g.cls.unram 1 _ ((ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.mem_latOne X g.ok.lev).1 h)
      rw [one_mul, ψ.map_one] at this
      rw [hw, this, lat h, Units.val_one, one_smul]
    obtain ⟨γ, rfl⟩ := h
    refine ext fun a => ?_
    have := Module.mem_annihilator.1 (kill (g.eq (princ γ.det))) (e a)
    rw [sub_smul, sub_eq_zero] at this
    rw [LinearMap.smul_apply, te, ← mv (γ := γ) (b := a) (by rw [mul_inv_cancel_left, inv_mul_cancel]; exact one_mem _), this, hw, X.cls_emb, smul_smul, mul_comm, ← Units.val_mul,
      ← ψ.map_mul, part_mul_compl, ← one_mul (princ _), g.cls.princ, ψ.map_one, Units.val_one, one_smul, Module.End.one_apply]
  have tρ (a) : t a = (w a⁻¹ : R) • ρ a := by rw [hρ, w.map_inv, smul_smul, Units.inv_mul, one_smul]
  have sh {v} (hv : v ∉ S) : t (shift v) = (ψ (unif v) : R) • ρ (shift v) := by rw [tρ, hw, cls_shift X g.ok.lev hv]
  refine eq_zero_of_mass ρ (g.isUnit X) kill (g₀ := e 1) (fun z => Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_) (sp z)) m one
    (pic_ind X g.ok.lev (fun _ => by rw [ρ.map_one]; rfl) (fun a b x y z => by rw [ρ.map_mul, Module.End.mul_apply, x, y]) fun v hv z => ?_)
    (pic_ind X g.ok.lev (by rw [ρ.map_one]; rfl) (fun a b x y => by rw [ρ.map_mul, Module.End.mul_apply, y, x]) fun v hv => ?_) h
  · rw [← mul_one a, ← inv_inv a, ← te, tρ]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [← (ψ (unif v)).isUnit.smul_left_cancel, ← mh v hv z, sh hv, LinearMap.smul_apply, m.map_smul]
  · exact fixed_of_unipotent (g.isUnit X) (by rw [← ρ.map_pow, pow_card_eq_one', ρ.map_one]) (g.nil _) (sh hv ▸ hz v hv)

variable (S χ ψ) in
def HasMass {Ψ : OrdinaryCoefficientSystem 1 K R R} (h : IsDifferentialGraded R Ψ.Ch) (T : h.cx ⟶ h.cx) (c : R) : Prop := ∃ m : h.cx.X 0 →ₗ[R] R ⧸ RankOneIdeal S χ, (∀ y, m (CyclicPatchedModules.dif h.cx (0 - 1) 0 y) = 0) ∧ (∃ y, m y = 1) ∧
  (∀ v ∉ S, ∀ y, m ((h.toHom h (Cx.hecke v 1 Ψ)).f 0 y) = (-ψ (unif v) : R) • m y) ∧ ∀ y, m (T.f 0 y) = c • m y

theorem toHom_proj_degree_zero [DifferentialGrading M] (h : IsDifferentialGraded R M) {f : Module.End R M} (k : IsHom 0 f) : ∀ x, (h.toHom h f).f 0 (Pat.RankOne₂.pr h 0 x) = Pat.RankOne₂.pr h 0 (f x) :=
  ExactFreeChains.val_ind h (fun i x => h.val_injective <| (h.val_toHom h k _).trans <| by
    rw [Pat.RankOne₂.val_proj_eq_part, Pat.RankOne₂.val_proj_eq_part, ← h.val_toHom h k, h.part_apply _ (h.val_mem _), h.part_apply _ (h.val_mem _), h.val_toHom h k, apply_ite f, f.map_zero])
    fun x y a b => by simp only [map_add, a, b]

theorem commute_H₀ {Y : ArtinAllFields.OperatorCalculus.Cx R} {U T : Y ⟶ Y} (h : Nonempty (Homotopy (U ≫ T - T ≫ U) 0)) : Commute (H₀ U) (H₀ T) := by
  have := congrArg ModuleCat.Hom.hom ((Homotopy.equivSubZero.symm h.some).homologyMap_eq 0).symm
  rwa [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, ModuleCat.hom_comp] at this

theorem piece_aux [DifferentialGrading M] (h : IsDifferentialGraded R M) {ι J V : Type} [Fintype ι] {S : Set V} {𝔞 : Ideal R} (o : ι → J) (b : J → M) (f : J → Module.End R M) (hf : ∀ a, IsHom 0 (f a))
    (sum : ∀ y, ∃ (r : ι → R) (z : _), h.val 0 y = ∑ c, r c • b (o c) + d z) (sh : V → J) (w : V → R)
    (inj : ∀ (N : Type) [AddCommGroup N] [Module R N] (π : M →ₗ[R] N), (∀ x, π (d x) = 0) → ∀ t : J → Module.End R N, (∀ a x, t a (π x) = π (f a x)) →
      (∀ z, z ∈ Submodule.span R (.range fun a => π (b a))) → ∀ m : N →ₗ[R] R ⧸ 𝔞, (∃ z, m z = 1) → (∀ v ∉ S, ∀ z, m (t (sh v) z) = w v • m z) →
      ∀ z, (∀ v ∉ S, z ∈ Module.End.maxGenEigenspace (-t (sh v)) (-1)) → m z = 0 → z = 0)
    (U : V → (h.cx ⟶ h.cx)) (hU : ∀ v ∉ S, ∃ k : Module.End R M, U v = h.toHom h k ∧ ∀ x, k x = -f (sh v) x) {T : h.cx ⟶ h.cx} {c : R} (comm : ∀ v, Commute (H₀ (U v)) (H₀ T)) (m : h.cx.X 0 →ₗ[R] R ⧸ 𝔞)
    (md : ∀ y, m (CyclicPatchedModules.dif h.cx (0 - 1) 0 y) = 0) (one : ∃ y, m y = 1) (mh : ∀ v ∉ S, ∀ y, m ((U v).f 0 y) = -w v • m y) (mT : ∀ y, m (T.f 0 y) = c • m y) :
    ∀ z, (∀ v ∉ S, z ∈ (H₀ (U v)).maxGenEigenspace (-1)) → H₀ T z = c • z := by
  have top := exists_top (M := R ⧸ 𝔞) h.cx (ModuleCat.hom_ext (LinearMap.ext fun _ => (Pat.RankOne₂.cx_pos h one_pos).elim _ _))
  revert top comm
  generalize H₀ (Y := h.cx) = H
  generalize h.cx.homology 0 = N at H
  rintro comm ⟨π, sj, πd, nat, lift⟩ z hz
  obtain ⟨m', hm⟩ := lift m md
  have nat' {f : Module.End R M} (k : IsHom 0 f) (x) : H (h.toHom h f) (π (Pat.RankOne₂.pr h 0 x)) = π (Pat.RankOne₂.pr h 0 (f x)) := by rw [nat, toHom_proj_degree_zero h k]
  have eq {v} (hv : v ∉ S) : H (U v) = -H (h.toHom h (f (sh v))) := LinearMap.ext <| sj.forall.2 fun y => by
    obtain ⟨k, e, n⟩ := hU v hv
    obtain rfl : k = -f (sh v) := LinearMap.ext n
    rw [e, ← Pat.RankOne₂.proj_val_eq_self h y, nat' (f := -f _) (hf _).neg, LinearMap.neg_apply, LinearMap.neg_apply, nat' (hf _), map_neg, map_neg]
  have πd (x) : (π ∘ₗ Pat.RankOne₂.pr h 0) (d x) = 0 := (congrArg π (Pat.RankOne₂.differential_proj h (j := 0 - 1) (k := 0) rfl x).symm).trans (πd _)
  refine sub_eq_zero.1 (inj N _ πd (fun a => H (h.toHom h (f a))) (fun a => nat' (hf a)) (sj.forall.2 fun y => ?_) m' (one.elim fun y e => ⟨_, (hm y).trans e⟩)
    (fun v hv => sj.forall.2 fun y => ?_) _ (fun v hv => ?_) ?_)
  · obtain ⟨r, z, e⟩ := sum y
    rw [← Pat.RankOne₂.proj_val_eq_self h y, ← π.comp_apply, e, map_add, πd, add_zero, map_sum]
    exact sum_mem fun c _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [← neg_inj, ← map_neg, ← LinearMap.neg_apply, ← eq hv, nat, hm, mh v hv, hm, neg_smul]
  · rw [← eq hv]; exact sub_mem (Module.End.mapsTo_maxGenEigenspace_of_comm (comm v) _ (hz v hv)) (Submodule.smul_mem _ _ (hz v hv))
  · obtain ⟨y, rfl⟩ := sj z; rw [map_sub, map_smul, nat, hm, hm, mT, sub_self]

theorem HasMass.piece {Ψ : OrdinaryCoefficientSystem 1 K R R} {h : IsDifferentialGraded R Ψ.Ch} {T c} (hm : HasMass S χ ψ h T c) (g : IsGlob p S χ ψ) (e : Ψ = X.one S χ) (U : Pl K → (h.cx ⟶ h.cx))
    (hU : ∀ v ∉ S, U v = h.toHom h (Cx.hecke v 1 Ψ)) (comm : ∀ v, Nonempty (Homotopy (U v ≫ T - T ≫ U v) 0)) :
    ∀ z, (∀ v ∉ S, z ∈ (H₀ (U v)).maxGenEigenspace (-1)) → H₀ T z = c • z := by
  subst e
  obtain ⟨m, md, one, mh, mT⟩ := hm
  have := @Fintype.ofFinite _ (finite_pic X S)
  have k := piece_aux h (S := S) (𝔞 := RankOneIdeal S χ) (Quotient.out : Pic X S → _) (gen X S χ · [default]) (tr X S χ) (isHom_tr X g.ok) (Pat.RankOne₂.exists_sum X g.ok h) shift (fun v => ψ (unif v))
    (fun _ _ _ π a t b c m d e _ => g.eq_zero X π a t b c m d e) U
  refine k (fun v hv => ⟨_, hU v hv, fun x => ?_⟩) (fun v => commute_H₀ (comm v)) m md one (fun v hv => ?_) mT
  · rw [hecke_eq X g.ok hv, if_neg one_ne_zero, if_pos rfl, LinearMap.neg_apply, shift]
  · rw [hU v hv]; exact mh v hv

variable {X} {δ : Fin 1 → (Af K)ˣ →* Rˣ}

theorem on_comm {N} {T U : Oper N R X S} (h : (T * U - U * T).Null) (π : Submodule R (GA K N → R)) : Nonempty (Homotopy (U.on π ∅ ≫ T.on π ∅ - T.on π ∅ ≫ U.on π ∅) 0) := by
  have su : X.IsSupp S ∅ := fun _ h => h.elim
  rw [Oper.on, Oper.on, dif_pos su, dif_pos su]
  exact ⟨h.choose ⟨R, π, ∅, su⟩⟩

theorem HasMass.onZero {T : Oper 1 R X S} {c} (hm : HasMass S (δ 0) ψ (Pat.isDG_ordinaryChains X S δ ∅) (T.on (X.principalSeriesAt R S δ) ∅) c) (g : IsGlob p S (δ 0) ψ)
    (comm : ∀ v, (T * Oper.hecke X S v 1 - Oper.hecke X S v 1 * T).Null) (z)
    (hz : ∀ v ∉ S, z ∈ (H₀ ((Oper.hecke X S v 1).on (X.principalSeriesAt R S δ) ∅)).maxGenEigenspace (-1)) : H₀ (T.on (X.principalSeriesAt R S δ) ∅) z = c • z :=
  hm.piece X g (Pat.RankOne₂.ord_one X S δ ∅) (fun v => (Oper.hecke X S v 1).on (X.principalSeriesAt R S δ) ∅) (fun _ hv => StageRingComparison.hecke_on δ g.ok.lev (fun _ h => False.elim h) hv 1)
    (fun v => on_comm (comm v) _) z hz

theorem IsGlob.hasMass_zeta (g : IsGlob p S (δ 0) ψ) (κ : X.KroneckerData R) {c} (e : Zeta.kernel κ 1 1 = c) {T la} (le : S ⊆ T) (lev : IsLev p T) (cl : IsClassFn T la) :
    HasMass S (δ 0) ψ (Pat.isDG_ordinaryChains X S δ ∅) ((Oper.zeta X S T c la).on (X.principalSeriesAt R S δ) ∅) (zetaOne κ T fun x => la x * ψ x) := by
  obtain ⟨m, a, b, z, t, -⟩ := Pat.RankOne₂.exists_mass X κ g.ok g.cls g.eq (Pat.RankOne₂.ord_one X S δ ∅) (Pat.isDG_ordinaryChains X S δ ∅) e
  have su : X.IsSupp S ∅ := fun _ h => h.elim
  rw [Oper.on, dif_pos su, Oper.zeta_apply (Side.isStdZ lev g.ok.nil (e ▸ Zeta.isKernel κ 1 1) cl) le]
  simp only [one_mul] at z
  exact ⟨m, a, b, t, z T le lev la cl⟩
end

open ArtinSoluble (NatHyperfilter)
variable {N : ℕ} {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {y : Datum N (StageRingProduct R) S}

structure IsSec (χ : S.H →* (StageRingProduct R)ˣ) (ψ : ∀ i : StageIndex₂, (Af D.K)ˣ →* (R i.1)ˣ) : Prop where
  cls : ∀ i : StageIndex₂, IsClassFn (D.lev S i.2) (ψ i)
  lim : ∀ a : StageIndex₂ → (Af D.K)ˣ, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (ψ i (a i)).val = (χ (S.sec (D.limCl S fun m => a (i.1, m)))).val i

theorem exists_sec (ok : y.Ok) (k) : ∃ ψ, IsSec D (y.δ k) ψ := by
  choose n o using FixedFieldPlaces.exists_order ok
  choose χ c e using fun j => D.exists_chrCl S (GlobalReciprocity.smooth_mk (ArtinSoluble.IsFiniteZpModule.isOpen_range_pow (p := p) S.LevelClassGroup (n j)))
  let f (i : StageIndex₂) := QuotientGroup.lift (powMonoidHom (p ^ n i.1) : S.LevelClassGroup →* S.LevelClassGroup).range (((y.at_ i).δ k).comp S.sec.toMonoidHom) (by
    rintro _ ⟨a, rfl⟩; exact (MonoidHom.map_pow ..).trans (o i.1 i.2 k _))
  exact ⟨fun i => (f i).comp (χ i.1 i.2), fun i => Pat.cls_comp (c i.1 i.2) (f i),
    fun a => Pat.StageUltrafilter₃.of_forall fun j => (e j fun m => a (j, m)).mono fun m e => congrArg (fun q => (f (j, m) q).val) e⟩

theorem pic (full : S.Full) : ∀ᶠ m in NatHyperfilter, ∀ x, ∃ y u, IsSUnit (D.lev S m) (x / y ^ p / princ u) := by
  have k : ∀ᶠ m in NatHyperfilter, ∀ x, ∃ y u, IsSUnit (S.st m) (x / y ^ p / princ u) := Pat.los fun x => by
    obtain ⟨z, e⟩ := (BaseChange₃.UnitsAndCharacters.surj_of_full full).comp S.localArtinSymbol_surjective (S.recCl x)
    filter_upwards [(GlobalReciprocity.rc_pow S 1 (x / fun m => part (S.st m) (z m))).1 ⟨1, by
      rw [one_pow, eq_comm, ← GlobalReciprocity.recCl_eq, MonoidHom.map_div, div_eq_one, ← e, S.isRecCl.unram _ (.of_forall fun m => GlobalReciprocity.part_mem_sUnits _ _), StageFunctoriality.localArtinSymbol_part_stage]; rfl⟩] with m ⟨y, u, a, h, e⟩
    rw [Pi.div_apply, div_eq_iff_eq_mul, pow_one, mul_assoc] at e
    exact ⟨y, a, by rw [e, div_div, mul_div_cancel_left]; exact (GlobalReciprocity.SU _).mul_mem (GlobalReciprocity.part_mem _ h) (GlobalReciprocity.part_mem_sUnits _ _)⟩
  have tr {L : Type} [Field L] [NumberField L] {f f'} {g : Pl D.K → Pl L} (s : FixedFieldPlaces.Same f f' g) {V : Set (Pl D.K)} {V' : Set (Pl L)} (e : g '' V = V')
      (h : ∀ x : (Af L)ˣ, ∃ (y : (Af L)ˣ) (u : Lˣ), IsSUnit V' (x / y ^ p / princ u)) : ∀ x, ∃ y u, IsSUnit V (x / y ^ p / princ u) := by cases s; rwa [← e, Set.image_id] at h
  filter_upwards [FixedFieldPlaces.ae_same D, FixedFieldPlaces.placeToStage_lev D S, k] with m s using tr s

variable {D} in
theorem IsSec.isGlob {k ψ} (h : IsSec D (y.δ k) ψ) (ok : y.Ok) (full : S.Full) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, IsGlob p (D.lev S i.2) (D.stageCharacter₂ y i k) (ψ i) := by
  have nil : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ x, IsNilpotent ((ψ i x).val - 1) := Pat.los fun a => (h.lim a).mono fun i e => by
    rw [e]; exact (FixedFieldPlaces.nil_iff (ok.ring _) _).2 ((ok.small i).δ k _)
  have eq : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ x, (D.stageCharacter₂ y i k (part (D.lev S i.2) x)).val - ψ i (part (D.lev S i.2) x) ∈ RankOneIdeal (D.lev S i.2) (D.stageCharacter₂ y i k) := Pat.los fun a => by
    let b (j) := D.lim S fun m => part (D.lev S m) (a (j, m))
    choose u su e using fun j => D.exists_units full (Set.empty_subset _) (a := b j / S.sec (S.art (b j)))
      (S.mem_U.2 (by rw [map_div, (BaseChange₃.UnitsAndCharacters.hypU full).artin_section, div_self'])) fun _ h => h.elim
    filter_upwards [h.lim fun i => part (D.lev S i.2) (a i), D.chrs_eq_delta_lim ok fun i => part (D.lev S i.2) (a i),
      D.chrs_eq_delta_lim ok fun i => part (D.lev S i.2) (princ (u i.1 i.2))] with i h₁ h₂ h₃
    refine Ideal.mem_of_dvd _ ⟨((y.at_ i).δ k (S.sec (S.art (b i.1)))).val, ?_⟩ (Ideal.subset_span ⟨u i.1 i.2, by simpa only [Set.diff_empty] using su i.1 i.2, rfl⟩)
    rw [FixedFieldPlaces.lim_congr D S (b := fun m => princ (u i.1 m)) (.of_forall fun m => by rw [part_part, Set.inter_self]), e] at h₃
    rw [h₁, h₂, h₃, (D.isLimCl S).unram _ (.of_forall fun m => GlobalReciprocity.part_mem_sUnits _ _), sub_mul, ← Units.val_mul, ← MonoidHom.map_mul, div_mul_cancel, one_mul]; rfl
  filter_upwards [nil, eq, Pat.StageUltrafilter₃.of_forall (P := fun i => ∀ x, ∃ y u, IsSUnit (D.lev S i.2) (x / y ^ p / princ u)) fun _ => pic D full] with i nil eq pic
  exact ⟨⟨D.isLev S _, (ok.ring _).nil, fun _ => (D.isChar ok i).3 k⟩, pic, h.cls i, nil, eq⟩

end ArtinAllFields.EF.MC.MainConjecturePropagation.KatzOperator
