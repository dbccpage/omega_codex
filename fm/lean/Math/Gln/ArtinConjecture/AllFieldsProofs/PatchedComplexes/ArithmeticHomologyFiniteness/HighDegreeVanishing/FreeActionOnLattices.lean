import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HighDegreeVanishing.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Bounded
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HighDegreeVanishing.LatticeDecomposition
noncomputable section
open scoped Classical Pointwise Topology
namespace ArtinAllFieldsProofs.NeatLevelResolution.CoefficientLatticeDecomposition
open Function ArtinAllFields.Ch ArtinAllFields.Ch.Sys ArtinAllFields.Cx ArtinAllFields.Cx.BorelIwasawa ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Bd
set_option linter.unusedSectionVars false
variable {p N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] (X : Side p K)
  {S : Set (Pl K)} {A : Set (Pos K)} {U : Subgroup (GA K N)}

theorem part_compl_nat (lev : IsLev p S) (z : GA K N) : part Sᶜ (X.nat z) = part Sᶜ z := by
  have hP : ∀ v ∈ X.P, v ∈ S := by
    obtain ⟨θ, n, -, -, e⟩ := X.quad
    intro v hv
    rw [e] at hv
    exact lev.wild hv.1
  refine ga_ext fun v => ?_
  by_cases hv : v ∈ S
  · simp [hv]
  · have : v ∉ X.P := fun h => hv (hP v h)
    simp [hv, this]

theorem eq_one_of_fix (lev : IsLev p S) (neat : ArtinAllFieldsProofs.NeatLevelResolution.IsNeatOff S U) {γ : GeneralLinearOver K N} (fin : IsOfFinOrder γ) {a : GA K N}
    (h : X.emb γ • (a : GA K N ⧸ ArtinAllFields.Cx.Tr.off S U) = a) : γ = 1 := by
  have h' : a⁻¹ * X.emb γ * a ∈ ArtinAllFields.Cx.Tr.off S U := by
    have := QuotientGroup.eq.1 h
    have := (ArtinAllFields.Cx.Tr.off S U).inv_mem this
    simpa [mul_assoc] using this
  refine neat (X.nat a) γ ?_ fin
  rw [ArtinAllFields.Cx.Tr.mem_off] at h'
  have e : part Sᶜ ((X.nat a)⁻¹ * rat γ * X.nat a) = part Sᶜ (a⁻¹ * X.emb γ * a) := by
    rw [← part_compl_nat X lev (a⁻¹ * X.emb γ * a)]
    simp [Side.emb, Side.nat_nat]
  rw [e]
  exact ⟨_, h', by simp [part_part]⟩

theorem ite_latticeClasses_mem_coef (lv : IsLevelSubgroup p U) {π : Submodule R (GA K N → W)} (E : Set (GA K N ⧸ ArtinAllFields.Cx.Tr.off S U)) {f : GA K N → W}
    (m : f ∈ coef S U π) : (fun a : GA K N => if (QuotientGroup.mk a : GA K N ⧸ ArtinAllFields.Cx.Tr.off S U) ∈ E then f a else 0) ∈ coef S U π := by
  obtain ⟨m1, m2, m3, C, hC, m4⟩ := m
  have cls_part (a : GA K N) (b : GA K N) : ((a * part S b : GA K N) : GA K N ⧸ ArtinAllFields.Cx.Tr.off S U) = a :=
    QuotientGroup.eq.2 (by simpa using ArtinAllFields.Cx.Tr.part_mem_off (U := U) (subset_refl S) (a := b⁻¹))
  have cls_u (a : GA K N) (u) (hu : u ∈ U) : ((a * part Sᶜ u : GA K N) : GA K N ⧸ ArtinAllFields.Cx.Tr.off S U) = a :=
    QuotientGroup.eq.2 (by simpa [ArtinAllFields.Cx.Tr.mem_off, part_part] using lv.part Sᶜ _ (U.inv_mem hu))
  refine ⟨fun x => ?_, fun u hu a => ?_, ?_, C, hC, fun a n => by simp [m4 a n]⟩
  · simp only [cls_part]
    split_ifs
    · exact m1 x
    · exact π.zero_mem
  · simp only [cls_u a u hu, m2 u hu a]
  ·
    have ev : ∀ᶠ x in 𝓝 (1 : GA K N), ∀ c ∈ C, c⁻¹ * part Sᶜ x * c ∈ U := by
      refine hC.eventually_forall_of_forall_eventually fun c _ => ?_
      have cont : Continuous fun z : GA K N × GA K N => z.2⁻¹ * part Sᶜ z.1 * z.2 := by
        have := continuous_part (K := K) (B := Matrix (Fin N) (Fin N) (Af K)) Sᶜ
        fun_prop
      have : (fun z : GA K N × GA K N => z.2⁻¹ * part Sᶜ z.1 * z.2) (1, c) ∈ (U : Set (GA K N)) := by simp [U.one_mem]
      exact cont.continuousAt.preimage_mem_nhds (lv.isOpen.mem_nhds this)
    filter_upwards [m3, ev] with x hx hev a
    by_cases z : f a = 0
    · simp [hx, z]
    · have hc : part Sᶜ a ∈ C := by_contra fun n => z (m4 a n)
      have : ((x * a : GA K N) : GA K N ⧸ ArtinAllFields.Cx.Tr.off S U) = a := by
        refine QuotientGroup.eq.2 ?_
        rw [ArtinAllFields.Cx.Tr.mem_off]
        have := U.inv_mem (hev _ hc)
        simpa [mul_assoc] using this
      simp [hx, this]

theorem vanishes_zero_of_neat_level (lev : IsLev p S) (lv : IsLevelSubgroup p U) (neat : ArtinAllFieldsProofs.NeatLevelResolution.IsNeatOff S U) {π : Submodule R (GA K N → W)}
    {H : Type} [Group H] [Finite H] (ι : H →* GeneralLinearOver K N) (inj : Injective ι) (σ : Representation ℤ H (coef S U π))
    (hσ : ∀ g f a, (σ g f).1 a = f.1 ((X.emb (ι g))⁻¹ * a)) : Vanishes σ 0 := by
  have := Fintype.ofFinite H
  let mv (g : H) (q : GA K N ⧸ ArtinAllFields.Cx.Tr.off S U) : GA K N ⧸ ArtinAllFields.Cx.Tr.off S U := X.emb (ι g) • q
  have mv_mk (g : H) (a : GA K N) : mv g (QuotientGroup.mk a) = QuotientGroup.mk (X.emb (ι g) * a) := rfl
  have mv_mul (g h : H) (q) : mv g (mv h q) = mv (g * h) q := by simp [mv, mul_smul]
  have mv_one (q) : mv 1 q = q := by simp [mv]
  have free (g : H) (q) (e : mv g q = q) : g = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact inj ((eq_one_of_fix X lev neat (ι.isOfFinOrder (isOfFinOrder_of_finite g)) e).trans ι.map_one.symm)
  let orbit (q : GA K N ⧸ ArtinAllFields.Cx.Tr.off S U) : Set (GA K N ⧸ ArtinAllFields.Cx.Tr.off S U) := Set.range fun g => mv g q
  have orbit_mv (h : H) (q) : orbit (mv h q) = orbit q := by
    ext r
    simp only [orbit, Set.mem_range, mv_mul]
    exact ⟨fun ⟨g, e⟩ => ⟨g * h, e⟩, fun ⟨g, e⟩ => ⟨g * h⁻¹, by rw [inv_mul_cancel_right]; exact e⟩⟩
  let rep (q : GA K N ⧸ ArtinAllFields.Cx.Tr.off S U) := Classical.epsilon fun r => r ∈ orbit q
  have rep_mem (q) : rep q ∈ orbit q := Classical.epsilon_spec ⟨q, 1, mv_one q⟩
  have rep_mv (h : H) (q) : rep (mv h q) = rep q := by simp only [rep, orbit_mv]
  let D : Set (GA K N ⧸ ArtinAllFields.Cx.Tr.off S U) := {q | rep q = q}
  have exU (q) : ∃! g, mv g q ∈ D := by
    obtain ⟨g, hg⟩ := rep_mem q
    simp only at hg
    refine ⟨g, show rep (mv g q) = mv g q by rw [rep_mv, hg], fun g' (h' : rep (mv g' q) = mv g' q) => ?_⟩
    have e : mv g' q = mv g q := by rw [← h', rep_mv, hg]
    have : mv (g⁻¹ * g') q = q := by rw [← mv_mul, e, mv_mul, inv_mul_cancel, mv_one]
    exact (inv_mul_eq_one.1 (free _ q this)).symm
  let cut (g : H) : coef S U π →ₗ[ℤ] coef S U π :=
    { toFun := fun f => ⟨_, ite_latticeClasses_mem_coef lv {q | mv g q ∈ D} f.2⟩
      map_add' := fun f f' => Subtype.ext (funext fun a => by
        by_cases h : mv g (QuotientGroup.mk a) ∈ D <;> simp [h])
      map_smul' := fun c f => Subtype.ext (funext fun a => by
        by_cases h : mv g (QuotientGroup.mk a) ∈ D <;> simp [h]) }
  have cut_apply (g : H) (f : coef S U π) (a : GA K N) : (cut g f).1 a = if mv g (QuotientGroup.mk a) ∈ D then f.1 a else 0 :=
    by dsimp only [cut, LinearMap.coe_mk, AddHom.coe_mk]; by_cases h : mv g (QuotientGroup.mk a) ∈ D <;> simp [h]
  let j : coef S U π →ₗ[ℤ] H →₀ coef S U π := ∑ g, (Finsupp.lsingle g).comp ((σ g).comp (cut g))
  have j_apply (f) : j f = ∑ g, Finsupp.single g (σ g (cut g f)) := by simp [j]
  have key (g h : H) (f) : σ g (cut g (σ h f)) = σ (g * h) (cut (g * h) f) := Subtype.ext (funext fun b => by
    rw [hσ, cut_apply, hσ, hσ, cut_apply, mv_mk, mv_mk]
    simp [map_mul, mul_assoc])
  have eqv (h : H) (f) : j (σ h f) = Finsupp.mapDomain (fun x => x * h⁻¹) (j f) := by
    rw [j_apply, j_apply, Finsupp.mapDomain_finsetSum]
    simp only [Finsupp.mapDomain_single, key]
    refine (Finset.sum_congr rfl fun g _ => ?_).trans (Equiv.sum_comp (Equiv.mulRight h) (fun g => Finsupp.single (g * h⁻¹) (σ g (cut g f))))
    simp
  have sum (f) : ((j f).sum fun g y => σ g⁻¹ y) = f := by
    have jg (g : H) : j f g = σ g (cut g f) := by
      rw [j_apply, Finsupp.finsetSum_apply]; simp [Finsupp.single_apply]
    rw [Finsupp.sum_fintype _ _ (fun g => map_zero _)]
    simp only [jg]
    have inv (g : H) (y) : σ g⁻¹ (σ g y) = y := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    simp only [inv]
    refine Subtype.ext (funext fun a => ?_)
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [cut_apply]
    obtain ⟨g0, hg0, hu⟩ := exU (QuotientGroup.mk a)
    rw [Finset.sum_eq_single g0 (fun g _ ne => if_neg fun m => ne (hu g m)) (by simp), if_pos hg0]
  intro i hi
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨i - 1, by omega⟩
  exact Syzygy₂.acyclic σ j eqv sum n

theorem exactAt_res_of_neat_level (lev : IsLev p S) (lv : IsLevelSubgroup p U) (neat : ArtinAllFieldsProofs.NeatLevelResolution.IsNeatOff S U) (hA : A = ∅ ∨ A = .univ) {π : Submodule R (GA K N → W)}
    (Δ : Subgroup (GeneralLinearOver K N)) [Finite Δ] {n : ℤ} (lt : N + 1 < n) : ExactAt ((X.sys (coef S U π) A).res Δ.subtype).Ch n := by
  obtain ⟨P, hP⟩ := exists_forbidden (N := N) X hA
  have h : IsFunctionSystem (fun (γ : Δ) (i : SubspaceFlagVertex K N) => γ.1 • i) (X.emb.comp Δ.subtype) (coef S U π) (X.alive A) :=
    IsFunctionSystem.res (act := (· • ·)) (e := X.emb) ⟨X.valid_sys, fun _ _ l _ h F u => h F fun i m => u i (l m), fun _ _ _ => inv_mul_mem_support_of_smul X⟩ Δ
  have hZ : ∀ s a, a ∈ X.alive A s ↔ ∀ F, Shares s F → F ∉ P := fun s a => forall₂_congr fun F _ => hP F a
  rw [sys_res]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Representation R Δ (coef S U π), ∀ x f a, (ρ x f).1 a = f.1 ((X.emb.comp Δ.subtype x)⁻¹ * a) :=
    ⟨⟨⟨fun x => ⟨⟨fun f => ⟨fun a => f.1 ((X.emb.comp Δ.subtype x)⁻¹ * a), h.valid.sub_act x [] _ f.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, by ext; simp⟩,
      fun _ _ => by ext; simp [mul_assoc]⟩, fun _ _ _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : (GA K N → W) → coef S U π, ∀ f ∈ coef S U π, e f = f :=
    ⟨invFun Subtype.val, fun f m => invFun_eq (f := (Subtype.val : coef S U π → _)) ⟨⟨f, m⟩, rfl⟩⟩
  refine IsPt.exactAt (ι := fun γ : Δ => γ.1) (ρ := ρ) (ev := e) (P := P) rfl ⟨h.valid, fun _ => .of_comb fun r a ha b hb => Subtype.ext ?_,
    fun _ w => ⟨w, w.2, Subtype.ext (he _ w.2)⟩,
    fun γ s f m => Subtype.ext ((he _ (h.valid.sub_act γ s f m)).trans (funext fun a => by rw [hρ, he f m]; rfl)), fun s f m => ?_⟩
    (fun γ => forbidden_move X hP γ.1) (fun H => ?_) lt
  · rw [he _ (add_mem (Submodule.smul_mem _ r ha) hb), Submodule.coe_add, Submodule.coe_smul, he a ha, he b hb]
  · rw [← Submodule.coe_eq_zero, he f m, funext_iff]
    change (∀ a ∈ X.alive A s, f a = 0) ↔ _
    simp only [hZ, Pi.zero_apply]; clear * -; grind
  refine acyclic_of _ (MulEquiv.refl H) fun σ hσ => vanishes_zero_of_neat_level X lev lv neat (Δ.subtype.comp H.subtype)
    (Subtype.val_injective.comp Subtype.val_injective) σ fun g f a => ?_
  rw [show σ g f = ρ g.1 f from hσ g f, hρ]
  rfl

end ArtinAllFieldsProofs.NeatLevelResolution.CoefficientLatticeDecomposition
