import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.DecompositionGroups.EulerCharacteristic
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.Demushkin
import Gln.ArtinConjecture.AllFields.GaloisPoints.ZariskiTangent
import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YLocal
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal Filter Topology Function Multiplicative Matrix
open IsLocalRing (maximalIdeal ResidueField residue)

theorem subring_eq_top {R Λ ι : Type} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)]
    (f : R →+* Λ) (W : Subring Λ) (hf : ∀ a, f a ∈ W) (hm : (maximalIdeal R).map f ≤ maximalIdeal Λ)
    (r : ι → Λ) (hr : Ideal.span (Set.range r) = maximalIdeal Λ) (rW : ∀ i, r i ∈ W) {q : ℕ}
    (hq : ∀ i, r i ^ q ∈ (maximalIdeal R).map f) (nat : ∀ x, ∃ w ∈ W, x - w ∈ maximalIdeal Λ) : W = ⊤ := by
  let K := (maximalIdeal R).map f
  obtain ⟨L, hL⟩ : ∃ L, maximalIdeal Λ ^ L ≤ K :=
    Ideal.exists_pow_le_of_le_radical_of_fg
      (hr.ge.trans (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact ⟨q, hq i⟩))) (IsNoetherian.noetherian _)
  have st : ∀ (j : ℕ) (x : Λ), ∃ w ∈ W, x - w ∈ maximalIdeal Λ ^ j := fun j => by
    induction j with
    | zero => exact fun x => ⟨0, W.zero_mem, by simp⟩
    | succ j ih =>
      have step : ∀ y ∈ Ideal.span (Set.range r), ∃ w ∈ W, w ∈ maximalIdeal Λ ∧ y - w ∈ maximalIdeal Λ ^ (j + 1) :=
        fun y hy => by
          induction hy using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨i, rfl⟩ := hx
            exact ⟨r i, rW i, hr ▸ Ideal.subset_span ⟨i, rfl⟩, by simp⟩
          | zero => exact ⟨0, W.zero_mem, by simp, by simp⟩
          | add a b _ _ ha hb =>
            obtain ⟨w, h1, h2, h3⟩ := ha
            obtain ⟨w', h1', h2', h3'⟩ := hb
            exact ⟨w + w', W.add_mem h1 h1', add_mem h2 h2', by rw [add_sub_add_comm]; exact add_mem h3 h3'⟩
          | smul c a _ ha =>
            obtain ⟨w, h1, h2, h3⟩ := ha
            obtain ⟨cw, c1, c3⟩ := ih c
            refine ⟨cw * w, W.mul_mem c1 h1, Ideal.mul_mem_left _ _ h2, ?_⟩
            rw [smul_eq_mul, show c * a - cw * w = c * (a - w) + (c - cw) * w by ring]
            exact add_mem (Ideal.mul_mem_left _ _ h3) (by rw [pow_succ]; exact Ideal.mul_mem_mul c3 h2)
      intro x
      obtain ⟨w0, h0, h0'⟩ := nat x
      obtain ⟨w, h1, _, h3⟩ := step (x - w0) (hr.ge h0')
      exact ⟨w0 + w, W.add_mem h0 h1, by rwa [← sub_sub]⟩
  letI := f.toAlgebra
  have top : ∀ n : ℕ, ∀ y, y ∈ maximalIdeal R ^ n • (⊤ : Submodule R Λ) → y ∈ (maximalIdeal R).map f ^ n :=
    fun n y hy => by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow] at hy
      exact hy
  have : IsHausdorff (maximalIdeal R) Λ := ⟨fun y hy => IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal Λ) Λ) y
    fun n => SModEq.sub_mem.2 (by
      simpa using Ideal.pow_right_mono hm n (top n _ (SModEq.sub_mem.1 (hy n))))⟩
  have : Finite (Λ ⧸ maximalIdeal Λ) := inferInstanceAs (Finite (ResidueField Λ))
  have : Finite (Λ ⧸ maximalIdeal Λ ^ L) := Ideal.finite_quotient_pow (IsNoetherian.noetherian _) L
  have : Finite (Λ ⧸ K) := Finite.of_surjective _ (Ideal.Quotient.factor_surjective hL)
  have ex : ∀ c : Λ ⧸ K, ∃ w ∈ W, Ideal.Quotient.mk K w = c := fun c => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨w, h1, h2⟩ := st L x
    exact ⟨w, h1, (Ideal.Quotient.eq.2 (hL h2)).symm⟩
  choose w wW wK using ex
  have hN : Submodule.span R (Set.range w) = ⊤ := by
    refine eq_top_of_complete (maximalIdeal R) (Submodule.fg_span (Set.finite_range _)) (eq_top_iff.2 fun x _ => ?_)
    refine Submodule.mem_sup.2 ⟨w (Ideal.Quotient.mk K x), Submodule.subset_span ⟨_, rfl⟩, x - w (Ideal.Quotient.mk K x), ?_, by ring⟩
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
    exact Ideal.Quotient.eq.1 (wK _).symm
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x ∈ Submodule.span R (Set.range w) := hN ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨c, rfl⟩ := hx; exact wW c
  | zero => exact W.zero_mem
  | add a b _ _ ha hb => exact W.add_mem (ha trivial) (hb trivial)
  | smul c a _ ha => exact W.mul_mem (hf c) (ha trivial)

variable {p : ℕ} [Fact p.Prime]

theorem lc_of_eventually {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] (f : G →* H)
    (h : ∀ᶠ x in 𝓝 (1 : G), f x = 1) : IsLocallyConstant f :=
  IsLocallyConstant.iff_eventually_eq _ |>.2 fun t => by
    have : Tendsto (fun t' => t⁻¹ * t') (𝓝 t) (𝓝 1) := by
      simpa using (continuous_const_mul t⁻¹).tendsto t
    filter_upwards [this.eventually h] with t' e
    rw [map_mul, map_inv, inv_mul_eq_one] at e
    exact e.symm

theorem isFreeFamily_single (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsFreeFamily p fun i : ι => ofAdd (Pi.single i 1 : ι → ℤ_[p]) := fun i =>
  ⟨{ toMonoidHom := MonoidHom.mk' (fun x => ofAdd (x.toAdd i)) (fun _ _ => rfl)
     continuous_toFun := continuous_ofAdd.comp ((continuous_apply i).comp continuous_toAdd) },
    congrArg ofAdd (Pi.single_eq_same i 1), fun j hj => congrArg ofAdd (Pi.single_eq_of_ne (Ne.symm hj) 1)⟩

variable {E : ImagQuad p} {F : Fld E} {v : F.Prime}

theorem free_or_small (hv : Wild v) (s : Dec v) (g : Fin (v.place.locDeg F.G + 1) → Dec v)
    (l : Fin (v.place.locDeg F.G + 1) → Dec v →ₜ* Multiplicative ℤ_[p])
    (dual : ∀ i j, l i (g j) = .ofAdd (if i = j then 1 else 0)) (hs : ∀ i, l i s = 1)
    (gen : ∀ (H : Type) [Group H] (f : Dec v →* H), IsLocallyConstant f → IsPGroup p f.range →
      f.range = Subgroup.closure (insert (f s) (Set.range (f ∘ g))))
    (J : Finset (Fin (v.place.locDeg F.G + 1)))
    {A : Type} [CommRing A] [IsCNL A] (z : Point A) (hp : (p : A) ∈ z.ker) (α : Dec v →* A) (hc : IsCont A α)
    (h1 : ∀ g, α g - 1 ∈ maximalIdeal A) (ht : α s = 1) :
    (∀ c : Fin (v.place.locDeg F.G + 1) → z.k, ∃ h : Dec v → z.k, IsCont A h ∧
      (∀ g g', h (g * g') = h g + z.f (α g) * h g') ∧ ∀ i ∈ J, h (g i) = c i) ∨
    ∃ t : Finset A, t.card ≤ J.card ∧ Der z.f (z.ker ∪ t) ≤ Der z.f (Set.range α) := by
  classical
  have kill : ∀ {H : Type} [Group H] (f : Dec v →* H), IsLocallyConstant f → IsPGroup p f.range → f s = 1 →
      (∀ i, f (g i) = 1) → ∀ x, f x = 1 := fun f hf hP h0 h x => by
    have hx : f x ∈ f.range := ⟨x, rfl⟩
    rw [gen _ f hf hP, Subgroup.closure_eq_bot_iff.2 (by
      rintro _ (rfl | ⟨i, rfl⟩)
      exacts [h0, h i]), Subgroup.mem_bot] at hx
    exact hx
  let B := A ⧸ z.ker
  let q : A →+* B := Ideal.Quotient.mk z.ker
  have hq : Surjective q := Ideal.Quotient.mk_surjective
  have : IsCNL B := isCNL_of_surjective_of_nontrivial q hq
  have pB : (p : B) = 0 := by rw [← map_natCast q]; exact Ideal.Quotient.eq_zero_iff_mem.2 hp
  have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).2 pB
  have hcm : (maximalIdeal B).comap q = maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective q hq)
  have hmB : (maximalIdeal A).map q = maximalIdeal B := by rw [← hcm, Ideal.map_comap_of_surjective q hq]
  let zB : B →+* z.k := Ideal.Quotient.lift z.ker z.f fun a ha => ha
  have zinj : Injective zB := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  let G := Multiplicative (Fin (v.place.locDeg F.G + 1) → ℤ_[p])
  let L : Dec v →ₜ* G :=
    { toMonoidHom := MonoidHom.mk' (fun h => ofAdd fun i => (l i h).toAdd) (fun a b => by
        rw [← ofAdd_add]; exact congrArg ofAdd (funext fun i => by simp))
      continuous_toFun := continuous_ofAdd.comp (continuous_pi fun i => continuous_toAdd.comp (map_continuous (l i))) }
  have Lg : ∀ i, L (g i) = ofAdd (Pi.single i 1) := fun i => by
    refine congrArg ofAdd (funext fun j => ?_)
    show (l j (g i)).toAdd = _
    rw [dual, toAdd_ofAdd, Pi.single_apply]
  have Ls : L s = 1 := by
    refine congrArg ofAdd (funext fun j => ?_)
    show (l j s).toAdd = _
    rw [hs]; rfl
  have : CompactSpace (Dec v) := (v.place.isClosed_D.preimage continuous_subtype_val).isClosedEmbedding_subtypeVal.compactSpace
  have Lsurj : Surjective L := by
    have cl : IsClosed (Set.range L) := (isCompact_range (map_continuous L)).isClosed
    have single : ∀ i (t : ℤ_[p]), ofAdd (Pi.single i t) ∈ Set.range L := by
      intro i t
      suffices hsub : Set.range (Nat.cast : ℕ → ℤ_[p]) ⊆ (fun t : ℤ_[p] => ofAdd (Pi.single i t)) ⁻¹' Set.range L from
        closure_minimal hsub (cl.preimage (continuous_ofAdd.comp (continuous_single i))) (PadicInt.denseRange_natCast t)
      rintro _ ⟨m, rfl⟩
      refine ⟨g i ^ m, ?_⟩
      rw [map_pow, Lg, ← ofAdd_nsmul, ← Pi.single_smul, nsmul_one]
    intro x
    have : x ∈ L.toMonoidHom.range := by
      rw [← ofAdd_toAdd x, ← Finset.univ_sum_single x.toAdd, ofAdd_sum]
      exact Subgroup.prod_mem _ fun i _ => single i _
    exact this
  haveI : IsAdicComplete (maximalIdeal (ZMod p)) (ZMod p) := by
    rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
  let Λ := Iwasawa (ZMod p) G
  have : Finite (ResidueField Λ) := by
    refine Finite.of_surjective ((residue Λ).comp (algebraMap (ZMod p) Λ)) fun x => ?_
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
    refine ⟨Iwasawa.aug (ZMod p) G x, Eq.symm ((Ideal.Quotient.eq).2 ?_)⟩
    rw [Iwasawa.maximalIdeal_eq, Iwasawa.mem_adicIdeal, map_sub, AlgHom.commutes]
    simp
  have pΛ : (p : Λ) = 0 := by rw [← map_natCast (algebraMap (ZMod p) Λ), ZMod.natCast_self, map_zero]
  have : CharP Λ p := (CharP.charP_iff_prime_eq_zero Fact.out).2 pΛ
  let χ : Dec v →* Λ := (Iwasawa.of (ZMod p)).comp L.toMonoidHom
  have χm : ∀ x : G, Iwasawa.of (ZMod p) x - 1 ∈ maximalIdeal Λ := fun x => by
    rw [Iwasawa.maximalIdeal_eq, Iwasawa.mem_adicIdeal]; simp
  have hpΛ : (p : Λ) ∈ maximalIdeal Λ := by simp [pΛ]
  have hχ : ∀ j : ℕ, ∀ᶠ x in 𝓝 1, χ x - 1 ∈ maximalIdeal Λ ^ j := fun j => by
    obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem (χ := Iwasawa.univChar (ZMod p) G) hpΛ χm j
    filter_upwards [(map_continuous L).continuousAt.preimage_mem_nhds
      (U.isOpen.mem_nhds (by rw [map_one]; exact U.one_mem))] with x hx
    exact hU _ hx
  have hE : Demushkin.Euler (fun x => χ x) (fun _ => (1 : Λ)) (v.place.locDeg F.G) :=
    euler hv hpΛ χ hχ _ fun M _ _ _ x m => by
      obtain ⟨w, hw⟩ := F.mu x.1.1 x.1.2
      rw [one_smul, ArtinSoluble.pmul_eq_of_cast (n := 1) (k := 1) (fun a => by
        rw [pow_one, ← Nat.cast_smul_eq_nsmul Λ, pΛ, zero_smul]) ?_, one_smul]
      rw [Nat.cast_one, ← map_one (PadicInt.toZModPow (p := p) 1), ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
        PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton]
      exact ⟨w, hw⟩
  obtain ⟨x', r', u, hu, hr', H⟩ := Demushkin.exists_pres hE fun x => χm (L x)
  have hspan : Ideal.span (Set.range r') = maximalIdeal Λ := by
    rw [hr']
    refine le_antisymm (Ideal.span_le.2 (by rintro _ ⟨x, rfl⟩; exact χm (L x))) fun x hx => ?_
    rw [Iwasawa.maximalIdeal_eq, Iwasawa.mem_adicIdeal] at hx
    have : x ∈ RingHom.ker (Iwasawa.aug (ZMod p) G) := by
      rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hx
      exact hx
    rw [Iwasawa.ker_aug] at this
    refine Ideal.span_le.2 ?_ this
    rintro _ ⟨y, -, rfl⟩
    obtain ⟨h, rfl⟩ := Lsurj y
    exact Ideal.subset_span ⟨h, rfl⟩
  let xs : Fin (v.place.locDeg F.G + 2) → Dec v := Fin.cons s g
  let U : Matrix _ _ Λ := Matrix.of fun j i => u (xs j) i
  have hU : IsUnit U.det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply]
    intro h0
    obtain ⟨y, y0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply y0
    let h : Dec v → ResidueField Λ := fun x => ∑ i, residue Λ (u x i) * y i
    have hx : ∀ i, h (x' i) = y i := fun i => by simp [h, hu, Pi.single_apply]
    have kr : ∀ a ∈ maximalIdeal Λ, ∀ m : ResidueField Λ, a • m = 0 := fun a ha m => by
      rw [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq, (IsLocalRing.residue_eq_zero_iff a).2 ha, zero_mul]
    obtain ⟨ch, lc⟩ := (H (ResidueField Λ) (fun m a ha => ⟨1, by rw [pow_one]; exact kr a ha m⟩) h).2
      ⟨Finset.sum_eq_zero fun i _ => kr _ (hspan.le (Ideal.subset_span ⟨i, rfl⟩)) _, fun x => by
        simp only [hx, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq]; rfl⟩
    have add : ∀ a b, h (a * b) = h a + h b := fun a b => by
      rw [ch a b]
      show h a + χ a • h b = _
      rw [← sub_add_cancel (χ a) 1, add_smul, one_smul, kr _ (show χ a - 1 ∈ maximalIdeal Λ from χm (L a)), zero_add]
    have pk : (p : ResidueField Λ) = 0 := by rw [← map_natCast (residue Λ), pΛ, map_zero]
    let f : Dec v →* Multiplicative (ResidueField Λ) := MonoidHom.mk' (fun x => ofAdd (h x)) fun a b => congrArg ofAdd (add a b)
    have hz : ∀ j, h (xs j) = 0 := fun j => congrFun hy j
    have := kill f (lc.comp ofAdd) (fun x => ⟨1, Subtype.ext (by
      rw [pow_one]
      show (x : Multiplicative (ResidueField Λ)) ^ p = 1
      rw [← ofAdd_toAdd (x : Multiplicative (ResidueField Λ)), ← ofAdd_nsmul, nsmul_eq_mul, pk, zero_mul, ofAdd_zero])⟩)
      (congrArg ofAdd (hz 0)) (fun i => congrArg ofAdd (by simpa [xs] using hz i.succ))
    funext i
    exact (hx i).symm.trans (congrArg toAdd (this (x' i)))
  let r := r' ᵥ* U⁻¹
  have hr : Ideal.span (Set.range r) = maximalIdeal Λ := by
    rw [← hspan]
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩
      show ∑ i, r' i * U⁻¹ i j ∈ Ideal.span (Set.range r')
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self i))
    · rintro _ ⟨j, rfl⟩
      rw [show r' = r ᵥ* U by
        show r' = (r' ᵥ* U⁻¹) ᵥ* U
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul U hU, Matrix.vecMul_one]]
      show ∑ i, r i * U i j ∈ Ideal.span (Set.range r)
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self i))
  obtain ⟨χ0, hχ0, hχ1, hχg⟩ := (isFreeFamily_single (p := p) (Fin (v.place.locDeg F.G + 1))).exists_char
    (maximalIdeal B) (by simp [pB]) (fun i => q (α (g i))) (fun i => by
      rw [← hmB, ← map_one q, ← map_sub]; exact Ideal.mem_map_of_mem q (h1 _))
  let αB : Dec v →* Bˣ := (q.toMonoidHom.comp α).toHomUnits
  have coe : ∀ x, (αB x : B) = q (α x) := fun x => rfl
  have hα : ∀ x, q (α x) = χ0 (L x) := fun x => by
    refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal B)).2 fun n => ?_
    rw [SModEq.sub_mem]
    simp only [smul_eq_mul, Ideal.mul_top]
    let mkn := Units.map (Ideal.Quotient.mk (maximalIdeal B ^ n)).toMonoidHom
    let f1 : Dec v →* (B ⧸ maximalIdeal B ^ n)ˣ := mkn.comp αB
    let f2 : Dec v →* (B ⧸ maximalIdeal B ^ n)ˣ := mkn.comp (χ0.comp L.toMonoidHom)
    obtain ⟨N, -, -, hN⟩ := hc
    have lc1 : IsLocallyConstant f1 := IsLocallyConstant.iff_eventually_eq _ |>.2 fun t => by
      filter_upwards [hN n t] with t' h
      refine Units.ext (Ideal.Quotient.eq.2 ?_)
      rw [coe, coe, ← map_sub, ← hmB, ← Ideal.map_pow]
      refine Ideal.mem_map_of_mem q ?_
      rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
      exact Submodule.smul_induction_on h (fun a ha b _ => Ideal.mul_mem_right _ _ ha) fun a b => add_mem
    obtain ⟨V, hV⟩ := hχ0 n
    have lc2 : IsLocallyConstant f2 := lc_of_eventually f2 (by
      filter_upwards [(map_continuous L).continuousAt.preimage_mem_nhds
        (V.isOpen.mem_nhds (by rw [map_one]; exact V.one_mem))] with x hx
      exact Units.ext ((Ideal.Quotient.eq.2 (hV _ hx)).trans (map_one _)))
    let f : Dec v →* (B ⧸ maximalIdeal B ^ n)ˣ := mkn.comp (αB / χ0.comp L.toMonoidHom)
    have fe : ∀ x, f x = f1 x / f2 x := fun x => map_div mkn _ _
    have lc : IsLocallyConstant f := by
      rw [show ⇑f = fun x => f1 x / f2 x from funext fe]; exact lc1.comp₂ lc2 (· / ·)
    have hP : IsPGroup p f.range := fun y => by
      obtain ⟨_, x, rfl⟩ := y
      refine ⟨n, Subtype.ext (Units.ext ?_)⟩
      show Ideal.Quotient.mk (maximalIdeal B ^ n) (((αB / χ0.comp L.toMonoidHom) x : Bˣ) : B) ^ p ^ n = 1
      rw [← map_pow, ← map_one (Ideal.Quotient.mk (maximalIdeal B ^ n)), Ideal.Quotient.eq]
      set y : Bˣ := (αB / χ0.comp L.toMonoidHom) x
      have hy : (y : B) - 1 ∈ maximalIdeal B := by
        have e : (y : B) * χ0 (L x) = q (α x) := by
          rw [← coe, ← Units.val_mul]; exact congrArg Units.val (div_mul_cancel _ _)
        have a1 : q (α x) - 1 ∈ maximalIdeal B := by
          rw [← hmB, ← map_one q, ← map_sub]; exact Ideal.mem_map_of_mem q (h1 x)
        have := sub_mem a1 (Ideal.mul_mem_left _ (y : B) (hχ1 (L x)))
        rwa [← e, mul_sub, mul_one, show (y : B) * χ0 (L x) - 1 - ((y : B) * χ0 (L x) - y) = y - 1 by ring] at this
      rw [show ((y : B) ^ p ^ n - 1) = ((y : B) - 1) ^ p ^ n by rw [sub_pow_char_pow, one_pow]]
      exact Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le (Ideal.pow_mem_pow hy _)
    have := kill f lc hP ?_ ?_ x
    · exact Ideal.Quotient.eq.1 (congrArg Units.val (div_eq_one.1 ((fe x).symm.trans this)))
    · rw [fe, div_eq_one]
      refine congrArg mkn (Units.ext ?_)
      show q (α s) = χ0 (L s)
      rw [ht, Ls, map_one, map_one, Units.val_one]
    · intro i
      rw [fe, div_eq_one]
      refine congrArg mkn (Units.ext ?_)
      show q (α (g i)) = χ0 (L (g i))
      rw [Lg, hχg]
  let φ : Λ →+* B := Iwasawa.eval (ZMod.castHom (dvd_refl p) B) (maximalIdeal B) χ0 hχ0
  have φχ : ∀ x, φ (χ x) = q (α x) := fun x => (Iwasawa.eval_of _ _ _ _ _).trans (hα x).symm
  have φm : (maximalIdeal Λ).map φ ≤ maximalIdeal B := by
    rw [← hspan, hr', Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    show φ (χ x - 1) ∈ maximalIdeal B
    rw [map_sub, map_one, φχ, ← hmB, ← map_one q, ← map_sub]
    exact Ideal.mem_map_of_mem q (h1 x)
  let ψ : Λ →+* z.k := zB.comp φ
  by_cases hfree : ∃ i, (∀ j ∈ J, i ≠ j.succ) ∧ ψ (r i) ≠ 0
  · left
    obtain ⟨i0, hi0, hne⟩ := hfree
    intro c
    letI : Module Λ z.k := Module.compHom z.k ψ
    have sm : ∀ (a : Λ) (m : z.k), a • m = ψ a * m := fun _ _ => rfl
    let y0 : Fin (v.place.locDeg F.G + 2) → z.k := Fin.cons 0 fun j => if j ∈ J then c j else 0
    let y := update y0 i0 (-(∑ i ∈ Finset.univ.erase i0, ψ (r i) * y0 i) / ψ (r i0))
    have rel : ∑ j, r j • y j = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), sm]
      rw [Finset.sum_congr rfl fun i hi => show r i • y i = ψ (r i) * y0 i by
        rw [sm]; simp [y, update_of_ne (Finset.ne_of_mem_erase hi)]]
      simp only [y, update_self]
      field_simp
      ring
    let y' : Fin (v.place.locDeg F.G + 2) → z.k := fun i => ∑ j, U⁻¹ i j • y j
    let N : Submodule Λ z.k := Submodule.span Λ (Set.range y')
    have yN : ∀ i, y' i ∈ N := fun i => Submodule.subset_span ⟨i, rfl⟩
    have : Module.Finite Λ N := Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range _))
    let h : Dec v → N := fun x => ∑ i, u x i • (⟨y' i, yN i⟩ : N)
    have hx : ∀ i, h (x' i) = ⟨y' i, yN i⟩ := fun i => Subtype.ext (by simp [h, hu, Pi.single_apply])
    have co : ∀ n : ℕ, Demushkin.Coc (fun x => χ x) ((maximalIdeal Λ ^ n • (⊤ : Submodule Λ N)).mkQ ∘ h) := fun n => by
      refine (H _ (fun m a ha => ⟨n, ?_⟩) _).2 ⟨?_, fun x => by
        simp only [Function.comp_apply, hx]
        rw [show h x = ∑ i, u x i • (⟨y' i, yN i⟩ : N) from rfl, map_sum]
        simp only [map_smul]⟩
      · obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
        rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul (Ideal.pow_mem_pow ha n) trivial
      · simp only [Function.comp_apply, ← map_smul, ← map_sum]
        rw [show ∑ i, r' i • h (x' i) = 0 from Subtype.ext ?_, map_zero]
        simp only [hx, Submodule.coe_sum, SetLike.val_smul, Submodule.coe_zero, y', Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm, ← rel]
        simp only [← Finset.sum_smul]
        rfl
    have : IsHausdorff (maximalIdeal Λ) N :=
      .of_le_jacobson _ _ (IsAdicComplete.le_jacobson_bot _)
    have coc : ∀ a b, h (a * b) = h a + χ a • h b := fun a b =>
      (IsHausdorff.eq_iff_smodEq (I := maximalIdeal Λ)).2 fun n => by
        have := (co n).1 a b
        simp only [Function.comp_apply, ← map_smul, ← map_add] at this
        exact this
    refine ⟨fun x => (h x : z.k), ⟨Submodule.span A (Set.range y'), Submodule.fg_span (Set.finite_range _), fun x => ?_, fun n t => ?_⟩,
      fun a b => ?_, fun j hj => ?_⟩
    · simp only [h, Submodule.coe_sum]
      refine sum_mem fun i _ => ?_
      obtain ⟨a, ha⟩ := hq (φ (u x i))
      have : (u x i • (⟨y' i, yN i⟩ : N) : N).1 = a • y' i := by
        show ψ (u x i) * y' i = z.f a * y' i
        rw [show ψ (u x i) = zB (q a) from congrArg zB ha.symm]; rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · have sub : ∀ m ∈ maximalIdeal Λ ^ n • (⊤ : Submodule Λ N),
          (m : z.k) ∈ Ring.jacobson A ^ n • Submodule.span A (Set.range y') := fun m hm => by
        refine Submodule.smul_induction_on hm (fun a ha b _ => ?_) fun a b ha hb => add_mem ha hb
        have : φ a ∈ (maximalIdeal A ^ n).map q := by
          rw [Ideal.map_pow, hmB]
          exact Ideal.pow_right_mono φm n (Ideal.map_pow φ _ n ▸ Ideal.mem_map_of_mem φ ha)
        obtain ⟨a', ha', e⟩ := (Ideal.mem_map_iff_of_surjective q hq).1 this
        have e' : ((a • b : N) : z.k) = a' • (b : z.k) := by
          show ψ a * (b : z.k) = z.f a' * b
          rw [show ψ a = zB (q a') from congrArg zB e.symm]; rfl
        rw [e', IsLocalRing.ringJacobson_eq_maximalIdeal]
        refine Submodule.smul_mem_smul ha' ?_
        obtain ⟨b, hb⟩ := b
        refine Submodule.span_induction (fun w hw => Submodule.subset_span hw) (zero_mem _) (fun _ _ _ _ => add_mem)
          (fun a w _ hw => ?_) hb
        obtain ⟨a'', e''⟩ := hq (φ a)
        have : a • w = a'' • w := by
          show ψ a * w = z.f a'' * w
          rw [show ψ a = zB (q a'') from congrArg zB e''.symm]; rfl
        show a • w ∈ _
        rw [this]; exact Submodule.smul_mem _ _ hw
      filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 (co n).2 t] with t' e
      simpa using sub _ ((Submodule.Quotient.eq _).1 e)
    · show (h (a * b) : z.k) = _
      rw [coc a b, Submodule.coe_add]
      show _ + ψ (χ a) * _ = _
      rw [show ψ (χ a) = zB (q (α a)) from congrArg zB (φχ a)]; rfl
    · have e : ∀ k, (h (xs k) : z.k) = y k := fun k => by
        simp only [h, y', Submodule.coe_sum, SetLike.val_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul]
        have := congrFun (congrFun (Matrix.mul_nonsing_inv U hU) k)
        simp only [Matrix.mul_apply] at this
        simp [U, Matrix.of_apply] at this ⊢
        simp [this, Matrix.one_apply]
      have := e j.succ
      simp only [xs, Fin.cons_succ] at this
      show (h (g j) : z.k) = _
      rw [this]
      simp [y, y0, update_of_ne (fun q => hi0 j hj q.symm), hj]
  · right
    push_neg at hfree
    choose σ hσ using hq
    refine ⟨J.image fun j => σ (φ (r j.succ)), Finset.card_image_le, fun d hd => ?_⟩
    obtain ⟨dadd, dmul, dk⟩ := hd
    have dq : ∀ a b, q a = q b → d a = d b := fun a b e => by
      have := dadd (a - b) b
      rwa [sub_add_cancel, dk _ (.inl (Ideal.Quotient.eq.1 e)), zero_add] at this
    let δ : Λ → z.k := fun x => d (σ (φ x))
    have zf : ∀ x, z.f (σ (φ x)) = ψ x := fun x => congrArg zB (hσ (φ x))
    have δadd : ∀ x y, δ (x + y) = δ x + δ y := fun x y =>
      (dq _ _ (by rw [hσ, map_add, map_add, hσ, hσ])).trans (dadd _ _)
    have δmul : ∀ x y, δ (x * y) = ψ x * δ y + ψ y * δ x := fun x y => by
      rw [← zf x, ← zf y]
      exact (dq _ _ (by rw [hσ, map_mul, map_mul, hσ, hσ])).trans (dmul _ _)
    have δ0 : δ 0 = 0 := by simpa using δadd 0 0
    have δ1 : δ 1 = 0 := by simpa using δmul 1 1
    have pk : (p : z.k) = 0 := by rw [← map_natCast zB, pB, map_zero]
    have δpow : ∀ x (m : ℕ), δ (x ^ (m + 1)) = (m + 1 : ℕ) * ψ x ^ m * δ x := fun x m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, δmul, ih, map_pow]; push_cast; ring
    let W : Subring Λ :=
      { carrier := {x | δ x = 0}
        zero_mem' := δ0
        one_mem' := δ1
        add_mem' := fun {a b} (ha : δ a = 0) (hb : δ b = 0) => show δ (a + b) = 0 by rw [δadd, ha, hb, add_zero]
        mul_mem' := fun {a b} (ha : δ a = 0) (hb : δ b = 0) => show δ (a * b) = 0 by rw [δmul, ha, hb]; simp
        neg_mem' := fun {a} (ha : δ a = 0) => show δ (-a) = 0 by
          have := δadd a (-a); rw [add_neg_cancel, δ0, ha, zero_add] at this; exact this.symm }
    have fr : ∀ x : Λ, frobenius Λ p x = x ^ p := fun x => rfl
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le
    have hW : W = ⊤ := by
      refine subring_eq_top (frobenius Λ p) W (fun a => ?_) ?_ r hr (fun i => ?_) (q := p) (fun i => ?_) fun x => ?_
      · show δ (a ^ p) = 0
        rw [show a ^ p = a ^ (p - 1 + 1) by rw [hp1], δpow, hp1, pk, zero_mul, zero_mul]
      · exact Ideal.map_le_iff_le_comap.2 fun a ha => Ideal.pow_mem_of_mem _ ha p (Fact.out : p.Prime).pos
      · show δ (r i) = 0
        by_cases hi : ∃ j ∈ J, i = j.succ
        · obtain ⟨j, hj, rfl⟩ := hi
          exact dk _ (.inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, hj, rfl⟩)))
        · push_neg at hi
          have : φ (r i) = 0 := zinj ((hfree i hi).trans (map_zero zB).symm)
          rw [show δ (r i) = δ 0 from congrArg d (by rw [this, map_zero φ]), δ0]
      · exact fr (r i) ▸ Ideal.mem_map_of_mem (frobenius Λ p) (hr.le (Ideal.subset_span ⟨i, rfl⟩))
      · refine ⟨algebraMap (ZMod p) Λ (Iwasawa.aug (ZMod p) G x), ?_, ?_⟩
        · rw [← ZMod.natCast_zmod_val (Iwasawa.aug (ZMod p) G x), map_natCast]; exact natCast_mem W _
        · rw [Iwasawa.maximalIdeal_eq, Iwasawa.mem_adicIdeal, map_sub, AlgHom.commutes]; simp
    refine ⟨dadd, dmul, ?_⟩
    rintro _ ⟨x, rfl⟩
    have : δ (χ x) = 0 := (hW ▸ Subring.mem_top (χ x) : χ x ∈ W)
    exact (dq _ _ (by rw [hσ, φχ])).trans this

end ArtinAllFieldsProofs.YLocal
