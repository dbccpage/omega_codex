import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.AllFields.Monodromy.FiniteGeneration
noncomputable section
namespace ArtinAllFieldsProofs.RatioQuotientCollision
open ArtinSoluble Iwasawa IsLocalRing

section level
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (ZMod p) R] {G : Type} [CommGroup G]

theorem colon_level {K K' : Ideal (MonoidAlgebra (ZMod p) G)} {a : MonoidAlgebra (ZMod p) G} (h : ∀ z, a * z ∈ K → z ∈ K')
    {Y : MonoidAlgebra R G} (hY : MonoidAlgebra.mapRingHom G (algebraMap (ZMod p) R) a * Y ∈ K.map (MonoidAlgebra.mapRingHom G (algebraMap (ZMod p) R))) :
    Y ∈ K'.map (MonoidAlgebra.mapRingHom G (algebraMap (ZMod p) R)) := by
  classical
  let j : MonoidAlgebra (ZMod p) G →+* MonoidAlgebra R G := MonoidAlgebra.mapRingHom G (algebraMap (ZMod p) R)
  let b := Module.Basis.ofVectorSpace (ZMod p) R
  let L : Module.Basis.ofVectorSpaceIndex (ZMod p) R → MonoidAlgebra R G →+ MonoidAlgebra (ZMod p) G := fun i =>
    { toFun := fun W => MonoidAlgebra.ofCoeff (W.coeff.mapRange (fun r => b.repr r i) (by simp))
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp }
  have Lc : ∀ i W g, (L i W).coeff g = b.repr (W.coeff g) i := fun i W g => by simp [L]
  have Ls : ∀ i g r, L i (MonoidAlgebra.single g r) = MonoidAlgebra.single g (b.repr r i) := fun i g r => by
    ext g'; rw [Lc]; simp [Finsupp.single_apply, apply_ite b.repr]; split <;> simp_all
  have Lj : ∀ i x W, L i (j x * W) = x * L i W := fun i x W => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | single g c =>
      induction W using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | single g' r =>
        simp only [j, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.single_mul_single, Ls]
        rw [← Algebra.smul_def, map_smul]; simp
  have mem : ∀ W ∈ K.map j, ∀ r i, L i (r * W) ∈ K := by
    intro W hW
    induction hW using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      intro r i
      rw [mul_comm, Lj]
      exact K.mul_mem_right _ hk
    | zero => simp
    | add x y _ _ hx hy => intro r i; rw [mul_add, map_add]; exact add_mem (hx r i) (hy r i)
    | smul s x _ hx => intro r i; rw [smul_eq_mul, ← mul_assoc]; exact hx _ i
  have LY : ∀ i, L i Y ∈ K' := fun i => h _ (by simpa [← Lj] using mem _ hY 1 i)
  let T := Y.coeff.support.biUnion fun g => (b.repr (Y.coeff g)).support
  have key : Y = ∑ i ∈ T, j (L i Y) * MonoidAlgebra.single (1 : G) (b i) := by
    ext g
    rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
    simp only [MonoidAlgebra.coeff_mul_single_one, j, MonoidAlgebra.coeff_mapRingHom, Lc]
    simp only [← Algebra.smul_def]
    by_cases hg : Y.coeff g = 0
    · simp [hg]
    conv_lhs => rw [← b.linearCombination_repr (Y.coeff g)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_subset (fun i hi => Finset.mem_biUnion.2 ⟨g, Finsupp.mem_support_iff.2 hg, hi⟩) fun i _ hi => by simp [Finsupp.notMem_support_iff.1 hi]
  rw [key]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem j (LY i))
end level
section down
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {R : Type} [CommRing R]

theorem exists_colon {Λ : Type} [CommRing Λ] [IsNoetherianRing Λ] (𝔮 M : Ideal Λ) [𝔮.IsPrime] {a : Λ} (ha : a ∉ 𝔮) (m : ℕ) :
    ∃ n, m ≤ n ∧ ∀ x, a * x ∈ 𝔮 ⊔ M ^ n → x ∈ 𝔮 ⊔ M ^ m := by
  obtain ⟨k, hk⟩ := (M.map (Ideal.Quotient.mk 𝔮)).exists_pow_inf_eq_pow_smul (Submodule.span (Λ ⧸ 𝔮) {Ideal.Quotient.mk 𝔮 a})
  refine ⟨m + k, Nat.le_add_right _ _, fun x hx => ?_⟩
  have hmk : ∀ n z, z ∈ 𝔮 ⊔ M ^ n ↔ Ideal.Quotient.mk 𝔮 z ∈ M.map (Ideal.Quotient.mk 𝔮) ^ n := fun n z => by
    rw [← Ideal.map_pow, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]
  rw [hmk] at hx ⊢
  have := (hk (m + k) (Nat.le_add_left _ _)).le (Submodule.mem_inf.2
    ⟨(Submodule.smul_mem_smul hx (Submodule.mem_top (x := (1 : Λ ⧸ 𝔮)))), Submodule.mem_span_singleton.2 ⟨Ideal.Quotient.mk 𝔮 x, by simp [mul_comm]⟩⟩)
  rw [Nat.add_sub_cancel] at this
  have := Submodule.smul_mono le_rfl inf_le_right this
  obtain ⟨y, hy, e⟩ := Submodule.mem_smul_span_singleton.1 this
  rwa [show Ideal.Quotient.mk 𝔮 x = y from mul_right_cancel₀ (fun e => ha (Ideal.Quotient.eq_zero_iff_mem.1 e)) (by simpa [mul_comm, smul_eq_mul] using e.symm)]

theorem proj_comp_mapCoeff [Algebra (ZMod p) R] (ι : ℤ_[p] →+* R) (hι : ι = (algebraMap (ZMod p) R).comp PadicInt.toZMod) (U : OpenSubgroup Γ) (x : Iwasawa ℤ_[p] Γ) :
    proj U (mapCoeff Γ ι x) = MonoidAlgebra.mapRingHom _ (algebraMap (ZMod p) R) (MonoidAlgebra.mapRingHom _ PadicInt.toZMod (proj U x)) := by
  rw [proj_mapCoeff, hι]
  induction proj U x using Level.induction <;> simp_all

theorem colon_iwasawa [IsLocalRing R] [IsNoetherianRing R] [PComplete p R] (hp0 : (p : R) = 0) (ι : ℤ_[p] →+* R)
    (𝔮 : Ideal (Iwasawa ℤ_[p] Γ)) [𝔮.IsPrime] (hp : (p : Iwasawa ℤ_[p] Γ) ∈ 𝔮) {a : Iwasawa ℤ_[p] Γ} (ha : a ∉ 𝔮) {y : Iwasawa R Γ}
    (hy : mapCoeff Γ ι a * y ∈ 𝔮.map (mapCoeff Γ ι)) : y ∈ 𝔮.map (mapCoeff Γ ι) := by
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp0
  let _ := ZMod.algebra R p
  have hι : ι = (algebraMap (ZMod p) R).comp PadicInt.toZMod := RingHom.ext fun z => by
    obtain ⟨c, hc⟩ : (p : ℤ_[p]) ∣ z - ((PadicInt.toZMod z).val : ℕ) := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [RingHom.comp_apply, sub_eq_iff_eq_add.1 hc, map_add, map_mul, map_natCast, hp0, zero_mul, zero_add]
    simp
  let f : Iwasawa ℤ_[p] Γ →+* Iwasawa R Γ := mapCoeff Γ ι
  let M := maximalIdeal (Iwasawa ℤ_[p] Γ)
  have fM : M.map f ≤ maximalIdeal (Iwasawa R Γ) := Ideal.map_le_iff_le_comap.2 fun z hz => by
    rw [Ideal.mem_comap, maximalIdeal_eq, mem_adicIdeal, aug_mapCoeff]
    rw [show M = _ from maximalIdeal_eq, mem_adicIdeal, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hz
    obtain ⟨c, hc⟩ := hz
    rw [hc, map_mul, map_natCast, hp0, zero_mul]; exact zero_mem _
  have step : ∀ m, y ∈ 𝔮.map f ⊔ maximalIdeal (Iwasawa R Γ) ^ m := fun m => by
    obtain ⟨n, mn, hn⟩ := exists_colon 𝔮 M ha m
    obtain ⟨U, hU⟩ := adicCont_univChar Γ (maximalIdeal ℤ_[p]) (PadicInt.maximalIdeal_eq_span_p.ge (Ideal.mem_span_singleton_self _)) n
    have kU : ∀ I : Ideal (Iwasawa ℤ_[p] Γ), 𝔮 ⊔ M ^ n ≤ I → augIdeal ℤ_[p] (U : Set Γ) ≤ I := fun I le => augIdeal_le.2 fun g hg => le (Submodule.mem_sup_right (by rw [show M = _ from maximalIdeal_eq]; exact hU g hg))
    let g : Iwasawa ℤ_[p] Γ →+* MonoidAlgebra (ZMod p) (Γ ⧸ U.toSubgroup) := (MonoidAlgebra.mapRingHom _ PadicInt.toZMod).comp (proj U).toRingHom
    have g_surj : Function.Surjective g := by
      intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, map_zero g⟩
      | add u v hu hv => obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; exact ⟨a + b, map_add g a b⟩
      | single u c =>
        obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective u
        exact ⟨algebraMap ℤ_[p] _ (c.val : ℤ_[p]) * of ℤ_[p] v, by simp [g, MonoidAlgebra.single_mul_single]⟩
    have g_ker : ∀ I : Ideal (Iwasawa ℤ_[p] Γ), 𝔮 ⊔ M ^ n ≤ I → RingHom.ker g ≤ I := fun I le z hz => by
      obtain ⟨c, hc⟩ : ∃ c, proj U z = proj U ((p : Iwasawa ℤ_[p] Γ) * c) := by
        have : ∀ W : Level ℤ_[p] U, MonoidAlgebra.mapRingHom _ PadicInt.toZMod W = 0 → ∃ C : Level ℤ_[p] U, W = (p : Level ℤ_[p] U) * C := fun W hW => by
          have d : ∀ g, (p : ℤ_[p]) ∣ W.coeff g := fun g => by
            rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
            simpa using congrArg (fun V => V.coeff g) hW
          choose C hC using d
          refine ⟨∑ g ∈ W.coeff.support, MonoidAlgebra.single g (C g), ?_⟩
          conv_lhs => rw [← MonoidAlgebra.sum_coeff_single W]
          rw [Finsupp.sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun g _ => by rw [hC, ← nsmul_eq_mul, ← nsmul_eq_mul, MonoidAlgebra.smul_single]
        obtain ⟨C, hC⟩ := this _ hz
        obtain ⟨c, rfl⟩ := proj_surjective U C
        exact ⟨c, by rw [map_mul, map_natCast]; exact hC⟩
      have : z - (p : Iwasawa ℤ_[p] Γ) * c ∈ I := kU I le (by rw [← ker_proj, RingHom.mem_ker, map_sub, hc, sub_self])
      simpa using add_mem this (I.mul_mem_right c (le (Submodule.mem_sup_left hp)))
    have key : proj U y ∈ ((𝔮 ⊔ M ^ m).map g).map (MonoidAlgebra.mapRingHom _ (algebraMap (ZMod p) R)) := by
      refine colon_level (K := (𝔮 ⊔ M ^ n).map g) (a := g a) (fun z hz => ?_) ?_
      · obtain ⟨x, rfl⟩ := g_surj z
        rw [← map_mul, ← Ideal.mem_comap, Ideal.comap_map_of_surjective g g_surj, ← RingHom.ker_eq_comap_bot, sup_eq_left.2 (g_ker _ le_rfl)] at hz
        exact Ideal.mem_map_of_mem g (hn x hz)
      · have := Ideal.mem_map_of_mem (proj (A := R) U).toRingHom hy
        rw [Ideal.map_map] at this
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, proj_comp_mapCoeff ι hι] at this
        rw [Ideal.map_map]
        refine Ideal.map_le_iff_le_comap.2 (fun q hq => ?_) this
        rw [Ideal.mem_comap, RingHom.comp_apply, RingHom.coe_coe, proj_comp_mapCoeff ι hι]
        exact Ideal.mem_map_of_mem ((MonoidAlgebra.mapRingHom _ (algebraMap (ZMod p) R)).comp g) (Submodule.mem_sup_left hq)
    rw [Ideal.map_map] at key
    have e : (MonoidAlgebra.mapRingHom _ (algebraMap (ZMod p) R)).comp g = (proj (A := R) U).toRingHom.comp f :=
      RingHom.ext fun z => (proj_comp_mapCoeff ι hι U z).symm
    rw [e, ← Ideal.map_map, AlgHom.toRingHom_eq_coe] at key
    obtain ⟨y', hy', ey⟩ := (Ideal.mem_map_iff_of_surjective _ (proj_surjective (A := R) U)).1 key
    have le : (𝔮 ⊔ M ^ m).map f ≤ 𝔮.map f ⊔ maximalIdeal (Iwasawa R Γ) ^ m := by
      rw [Ideal.map_sup, Ideal.map_pow]; exact sup_le_sup le_rfl (Ideal.pow_right_mono fM m)
    have ker : y - y' ∈ (𝔮 ⊔ M ^ m).map f := by
      have : y - y' ∈ augIdeal R (U : Set Γ) := by rw [← ker_proj, RingHom.mem_ker, map_sub]; exact sub_eq_zero.2 ey.symm
      refine (augIdeal_le.2 fun u hu => ?_) this
      rw [show of R u - 1 = f (of ℤ_[p] u - 1) by simp [f]]
      exact Ideal.mem_map_of_mem f ((sup_le_sup (le_refl 𝔮) (Ideal.pow_le_pow_right (I := M) mn) : 𝔮 ⊔ M ^ n ≤ 𝔮 ⊔ M ^ m) (Submodule.mem_sup_right (by rw [show M = _ from maximalIdeal_eq]; exact hU u hu)))
    exact le (by simpa using add_mem ker hy')
  by_contra hne
  have top : 𝔮.map f ≠ ⊤ := fun e => hne (e ▸ Submodule.mem_top)
  have : Nontrivial (Iwasawa R Γ ⧸ 𝔮.map f) := Ideal.Quotient.nontrivial_iff.2 top
  have loc : IsLocalRing (Iwasawa R Γ ⧸ 𝔮.map f) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have h1 : ((maximalIdeal (Iwasawa R Γ)).map (Ideal.Quotient.mk (𝔮.map f))) ≠ ⊤ := fun e => by
    have := congrArg (Ideal.comap (Ideal.Quotient.mk (𝔮.map f))) e
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 (le_maximalIdeal top), Ideal.comap_top] at this
    exact (maximalIdeal.isMaximal _).ne_top this
  have : Ideal.Quotient.mk (𝔮.map f) y = 0 := by
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ h1, Ideal.mem_iInf]
    intro m
    rw [← Ideal.map_pow, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]
    exact step m
  exact hne (Ideal.Quotient.eq_zero_iff_mem.1 this)

theorem going_down [IsLocalRing R] [IsNoetherianRing R] [PComplete p R] (hp0 : (p : R) = 0) (ι : ℤ_[p] →+* R)
    (𝔮 : Ideal (Iwasawa ℤ_[p] Γ)) [𝔮.IsPrime] (hp : (p : Iwasawa ℤ_[p] Γ) ∈ 𝔮) (𝔯 : Ideal (Iwasawa R Γ)) [𝔯.IsPrime]
    (le : 𝔮 ≤ 𝔯.comap (mapCoeff Γ ι)) : ∃ P ≤ 𝔯, P.IsPrime ∧ P.comap (mapCoeff Γ ι) = 𝔮 := by
  let S : Submonoid (Iwasawa R Γ) := 𝔮.primeCompl.map (mapCoeff Γ ι).toMonoidHom ⊔ 𝔯.primeCompl
  have dis : Disjoint (𝔮.map (mapCoeff Γ ι) : Set (Iwasawa R Γ)) S := Set.disjoint_left.2 fun z hz hzS => by
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := Submonoid.mem_sup.1 hzS
    exact hb (Ideal.map_le_iff_le_comap.2 le (colon_iwasawa hp0 ι 𝔮 hp ha hz))
  obtain ⟨P, hP, leP, disP⟩ := Ideal.exists_le_prime_disjoint _ S dis
  refine ⟨P, fun z hz => by_contra fun n => Set.disjoint_left.1 disP hz (Submonoid.mem_sup_right n), hP, ?_⟩
  exact le_antisymm (fun z hz => by_contra fun n => Set.disjoint_left.1 disP hz (Submonoid.mem_sup_left ⟨z, n, rfl⟩)) (Ideal.map_le_iff_le_comap.1 leP)

end down
end ArtinAllFieldsProofs.RatioQuotientCollision
