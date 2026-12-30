import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.HighComplex
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Pointwise Topology
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Ind ArtinAllFields.Cx.Lc ArtinAllFields.Zeta

variable {p n : ℕ} {K : Type} [Field K] [NumberField K] {T : Set (Pl K)}

theorem leviProjectionAtPlaces_eq (x : parabolicAtPlaces n T) {w : Fin n → Af K} {m : GA K n × GA K 1} (e : part T (x : GA K (n + 1)) = rad true w * levi m) :
    leviProjectionAtPlaces n T x = m := by
  show (split true (part T (x : GA K (n + 1)))).2 = m
  rw [e, split_eq]

theorem mem_highGrp {Hs : Subgroup (GA K n)} {x : GA K (n + 1)} {w : Fin n → Af K} {m : GA K n × GA K 1}
    (e : part T x = rad true w * levi m) (hm : m.1 ∈ Hs) (hc : part Tᶜ x ∈ cong p K (n + 1)) : x ∈ highGrp p T Hs := by
  have hx : x ∈ parabolicAtPlaces n T := ⟨w, m, e⟩
  have h1 : (⟨x, hx⟩ : parabolicAtPlaces n T) ∈ Hs.comap ((MonoidHom.fst _ _).comp (leviProjectionAtPlaces n T)) := by
    rw [Subgroup.mem_comap, MonoidHom.comp_apply, leviProjectionAtPlaces_eq ⟨x, hx⟩ e]; exact hm
  exact Subgroup.mem_inf.2 ⟨Subgroup.mem_map.2 ⟨⟨x, hx⟩, h1, rfl⟩, hc⟩

theorem highLeviFst_eq {Hs : Subgroup (GA K n)} (x : highGrp p T Hs) {w : Fin n → Af K} {m : GA K n × GA K 1}
    (e : part T (x : GA K (n + 1)) = rad true w * levi m) : (highL p T Hs x : GA K n) = m.1 := by
  have : (highL p T Hs x : GA K n) = (leviProjectionAtPlaces n T (Subgroup.inclusion (highGrp_le Hs) x)).1 := rfl
  rw [this, leviProjectionAtPlaces_eq (Subgroup.inclusion (highGrp_le Hs) x) e]

theorem highLeviSnd_eq {Hs : Subgroup (GA K n)} (x : highGrp p T Hs) {w : Fin n → Af K} {m : GA K n × GA K 1}
    (e : part T (x : GA K (n + 1)) = rad true w * levi m) : highLeviSnd p T Hs x = m.2 := by
  have : highLeviSnd p T Hs x = (leviProjectionAtPlaces n T (Subgroup.inclusion (highGrp_le Hs) x)).2 := rfl
  rw [this, leviProjectionAtPlaces_eq (Subgroup.inclusion (highGrp_le Hs) x) e]

theorem cls_part {N : ℕ} (X : Side p K) (a : GA K N) : X.cls (part T a) = part T (X.cls a) := by
  simp only [Side.cls, MonoidHom.comp_apply, X.nat_part]
  exact idele_ext fun v => by by_cases h : v ∈ T <;> simp [h]

variable [Fact p.Prime] {A W : Type} [CommRing A] [Algebra ℤ_[p] A] [AddCommGroup W] [Module A W] (X : Side p K)
  {π : Submodule A (GA K n → W)} {Hs : Subgroup (GA K n)} {ψ : Hs →* Aˣ} {χ : (Af K)ˣ →* Aˣ}

theorem eps_part_of (le : X.P ⊆ T) (y : (Af K)ˣ) : eps p X.P A (part T y) = eps p X.P A y := by
  simp only [eps, MonoidHom.comp_apply, part_part, Set.inter_eq_left.2 le]

theorem highChr_eq (x : highGrp p T Hs) {w : Fin n → Af K} {m : GA K n × GA K 1}
    (e : part T (x : GA K (n + 1)) = rad true w * levi m) (hm : m.1 ∈ Hs) :
    highChr X T (highL p T Hs) (highLeviSnd p T Hs) ψ χ x =
      ψ ⟨m.1, hm⟩ * eps p X.P A (X.cls m.1) * (χ * eps p X.P A ^ n)⁻¹ (part T (X.cls m.2)) := by
  have h1 : highL p T Hs x = ⟨m.1, hm⟩ := Subtype.ext (highLeviFst_eq x e)
  simp only [highChr, MonoidHom.mul_apply, MonoidHom.comp_apply, h1, highLeviSnd_eq x e, Subgroup.coe_subtype]

omit [Fact p.Prime] in
theorem isClosed_parabolicAtPlaces : IsClosed (parabolicAtPlaces n T : Set (GA K (n + 1))) := by
  have : (parabolicAtPlaces n T : Set (GA K (n + 1))) = ⋂ i : Fin n, {x : GA K (n + 1) | (part T x).val (Fin.last n) i.castSucc = 0} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe]
    exact (exists_rad_levi_iff (b := true)).trans (by simp)
  rw [this]
  exact isClosed_iInter fun i => isClosed_eq ((Units.continuous_val.comp (continuous_part T)).matrix_elem _ _) continuous_const

omit [Fact p.Prime] in
theorem continuous_leviProjectionAtPlaces_fst : Continuous ((MonoidHom.fst (GA K n) (GA K 1)).comp (leviProjectionAtPlaces n T)) := by
  refine continuous_of_val ?_
  refine continuous_matrix fun i j => ?_
  show Continuous fun z : parabolicAtPlaces n T => (leviProjectionAtPlaces n T z).1.val i j
  simp only [leviProjectionAtPlaces_fst_val]
  exact (Units.continuous_val.comp ((continuous_part (B := Matrix (Fin (n + 1)) (Fin (n + 1)) (Af K)) T).comp
    continuous_subtype_val)).matrix_elem _ _

theorem psi_one (h : (1 : GA K n) ∈ Hs) : ψ ⟨1, h⟩ = 1 := by rw [show (⟨1, h⟩ : Hs) = 1 from rfl, map_one]

theorem coef_of_ind (lT : IsLev p T) (hi : IsIndAt T π Hs ψ) (nil : IsNilpotent (p : A)) (f : GA K (n + 1) → W)
    (hf : IsInd (highChr X T (highL p T Hs) (highLeviSnd p T Hs) ψ χ) f) : f ∈ coef T (cong p K (n + 1)) (X.ind T π χ) := by
  have tc := X.totallyComplex
  have np : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have PT : X.P ⊆ T := fun v hv => lT.wild (by
    obtain ⟨θ, k, -, -, e⟩ := X.quad
    rw [e] at hv; exact hv.1)
  have act (y : GA K (n + 1)) {r : GA K (n + 1)} {w : Fin n → Af K} {m : GA K n × GA K 1}
      (e : part T r = rad true w * levi m) (hm : m.1 ∈ Hs) (hc : part Tᶜ r ∈ cong p K (n + 1)) :
      f (y * r) = (ψ ⟨m.1, hm⟩ * eps p X.P A (X.cls m.1) * (χ * eps p X.P A ^ n)⁻¹ (part T (X.cls m.2))) • f y := by
    have k := highChr_eq X (ψ := ψ) (χ := χ) ⟨r, mem_highGrp e hm hc⟩ e hm
    have := hf.eqv y ⟨r, mem_highGrp e hm hc⟩
    rw [k] at this
    exact this
  obtain ⟨D, cD, hD⟩ := hf.cpt
  have sl (x : GA K (n + 1)) : (fun b => f (x * part T b)) ∈ X.ind T π χ := by
    refine fun a => ⟨fun w => ?_, fun h => ?_, ?_⟩
    · have e : part T (part T (rad true w)) = rad true (idem T • w) * levi 1 := by
        rw [part_part, Set.inter_self, part_rad, map_one, mul_one]
      have := act (x * part T a) e Hs.one_mem (by rw [part_one_compl]; exact Subgroup.one_mem _)
      show f (x * part T (a * part T (rad true w))) = f (x * part T a)
      rw [map_mul, ← mul_assoc, part_part, Set.inter_self, this]
      simp [psi_one]
    · have e : part T (part T (levi ((1 : GA K n), h))) = rad true 0 * levi (1, part T h) := by
        rw [part_part, Set.inter_self, part_levi, map_one, rad_zero, one_mul]
      have := act (x * part T a) e Hs.one_mem (by rw [part_one_compl]; exact Subgroup.one_mem _)
      show f (x * part T (a * part T (levi (1, h)))) = _ • f (x * part T a)
      rw [map_mul, ← mul_assoc, part_part, Set.inter_self, this, cls_part, part_part, Set.inter_self]
      simp [psi_one, Units.smul_def]
    · refine (hi.mem _).2 ⟨fun g h => ?_, ?_, ?_⟩
      · have lm : levi (g * (h : GA K n), (1 : GA K 1)) = levi (g, 1) * levi ((h : GA K n), 1) := by
          rw [← map_mul, Prod.mk_mul_mk, one_mul]
        have e : part T (part T (levi ((h : GA K n), (1 : GA K 1)))) = rad true 0 * levi (part T (h : GA K n), 1) := by
          rw [part_part, Set.inter_self, part_levi, map_one, rad_zero, one_mul]
        have hm : part T (h : GA K n) ∈ Hs := hi.part_mem h.2
        have k := act (x * part T (a * part T (levi (g, 1)))) e hm (by rw [part_one_compl]; exact Subgroup.one_mem _)
        have ey : x * part T (a * part T (levi (g * (h : GA K n), 1))) =
            x * part T (a * part T (levi (g, 1))) * part T (levi ((h : GA K n), (1 : GA K 1))) := by
          simp only [lm, map_mul, part_part, Set.inter_self, mul_assoc]
        show ((eps p X.P A (X.cls (g * (h : GA K n)))⁻¹ : Aˣ) : A) • f (x * part T (a * part T (levi (g * (h : GA K n), 1)))) =
          ψ h • (((eps p X.P A (X.cls g)⁻¹ : Aˣ) : A) • f (x * part T (a * part T (levi (g, 1)))))
        rw [ey, k, hi.chi_part h, cls_part, eps_part_of X PT, map_one, map_one, map_one, mul_one, map_mul, mul_inv, map_mul,
          ← Units.smul_def, ← Units.smul_def, smul_smul, smul_smul]
        congr 1
        calc eps p X.P A (X.cls g)⁻¹ * eps p X.P A (X.cls (h : GA K n))⁻¹ * (ψ h * eps p X.P A (X.cls (h : GA K n)))
            = ψ h * eps p X.P A (X.cls g)⁻¹ * (eps p X.P A (X.cls (h : GA K n))⁻¹ * eps p X.P A (X.cls (h : GA K n))) := by ac_rfl
          _ = ψ h * eps p X.P A (X.cls g)⁻¹ := by rw [← map_mul, inv_mul_cancel, map_one, mul_one]
      · have l1 : IsLocallyConstant fun g : GA K n => ((eps p X.P A (X.cls g)⁻¹ : Aˣ) : A) :=
          ((eps_smooth X.P nil).comp_continuous ((continuous_cls X).inv)).comp (fun u : Aˣ => (u : A))
        have c : Continuous fun g : GA K n => x * part T (a * part T (levi (g, (1 : GA K 1)))) :=
          (continuous_const_mul x).comp ((continuous_part T).comp ((continuous_const_mul a).comp
            ((continuous_part T).comp (continuous_levi.comp (continuous_id.prodMk continuous_const)))))
        exact l1.comp₂ (hf.lc.comp_continuous c) (· • ·)
      · set y := x * part T a
        have hK : IsCompact (part T '' ((fun d => y⁻¹ * d) '' D)) :=
          (cD.image (continuous_const_mul _)).image (continuous_part T)
        let E : Set (parabolicAtPlaces n T) := Subtype.val ⁻¹' (part T '' ((fun d => y⁻¹ * d) '' D))
        have cE : IsCompact E := isClosed_parabolicAtPlaces.isClosedEmbedding_subtypeVal.isCompact_preimage hK
        refine ⟨(fun z : parabolicAtPlaces n T => ((leviProjectionAtPlaces n T z).1 : GA K n)) '' E, cE.image continuous_leviProjectionAtPlaces_fst, fun g nz => ?_⟩
        have nz' : f (y * part T (levi (g, (1 : GA K 1)))) ≠ 0 := by
          intro z
          apply nz
          show ((eps p X.P A (X.cls g)⁻¹ : Aˣ) : A) • f (x * part T (a * part T (levi (g, 1)))) = 0
          rw [map_mul, part_part, Set.inter_self, ← mul_assoc]
          change _ • f (y * part T (levi (g, 1))) = 0
          rw [z, smul_zero]
        obtain ⟨k, hk⟩ := hD _ nz'
        obtain ⟨w, hw⟩ := exists_part_eq_radical_mul_leviProjectionAtPlaces (Subgroup.inclusion (highGrp_le Hs) k)
        set m := leviProjectionAtPlaces n T (Subgroup.inclusion (highGrp_le Hs) k)
        have hw' : part T (k : GA K (n + 1)) = rad true w * levi m := hw
        have ez : part T (part T (levi (g, (1 : GA K 1))) * part T (k : GA K (n + 1))) =
            rad true (Matrix.mulVec (radAct true (part T g, (1 : GA K 1))) w) * levi ((part T g, (1 : GA K 1)) * m) := by
          rw [map_mul, part_part, Set.inter_self, part_part, Set.inter_self, part_levi, map_one, hw', ← mul_assoc,
            levi_mul_rad, mul_assoc, ← map_mul]
        have hz : part T (levi (g, (1 : GA K 1))) * part T (k : GA K (n + 1)) ∈ parabolicAtPlaces n T := ⟨_, _, ez⟩
        have lz : (leviProjectionAtPlaces n T ⟨_, hz⟩).1 = part T g * m.1 := by rw [leviProjectionAtPlaces_eq ⟨_, hz⟩ ez, Prod.fst_mul]
        have hL : (highL p T Hs k : GA K n) = m.1 := highLeviFst_eq k hw'
        have m1 : m.1 ∈ Hs := by rw [← hL]; exact (highL p T Hs k).2
        have hm2 : (part Tᶜ g)⁻¹ * m.1 ∈ Hs := Hs.mul_mem (Hs.inv_mem (hi.sat _ (part_compl_one g))) m1
        have zE : (⟨_, hz⟩ : parabolicAtPlaces n T) ∈ E := by
          refine ⟨_, ⟨_, hk, rfl⟩, ?_⟩
          simp only [map_mul, part_part, Set.inter_self, map_inv, mul_assoc, inv_mul_cancel_left]
        have zv : ((leviProjectionAtPlaces n T ⟨_, hz⟩).1 : GA K n) = g * ((part Tᶜ g)⁻¹ * m.1) := by
          rw [lz, ← mul_assoc]
          congr 1
          rw [eq_mul_inv_iff_mul_eq, part_mul_compl]
        exact ⟨⟨_, hm2⟩, ⟨_, hz⟩, zE, zv⟩
  have inv (u : GA K (n + 1)) (hu : u ∈ cong p K (n + 1)) (b : GA K (n + 1)) : f (b * part Tᶜ u) = f b := by
    have e : part T (part Tᶜ u) = rad true 0 * levi 1 := by rw [part_compl_one]; simp
    have := act b e Hs.one_mem (by rw [part_part, Set.inter_self]; exact part_mem_cong _ hu)
    rw [this]; simp [psi_one]
  have supp (a : GA K (n + 1)) (nz : part Tᶜ a ∉ part Tᶜ '' D * (cong p K (n + 1) : Set (GA K (n + 1)))) : f a = 0 := by
    by_contra n'
    obtain ⟨h, hh⟩ := hD a n'
    have hc : part Tᶜ (h : GA K (n + 1)) ∈ cong p K (n + 1) := (Subgroup.mem_inf.1 h.2).2
    refine nz (Set.mem_mul.2 ⟨part Tᶜ (a * h), ⟨_, hh, rfl⟩, (part Tᶜ (h : GA K (n + 1)))⁻¹, (cong p K (n + 1)).inv_mem hc, ?_⟩)
    rw [map_mul, mul_inv_cancel_right]
  refine ⟨sl, inv, hf.smooth, ?_⟩
  exact ⟨_, (cD.image (continuous_part Tᶜ)).mul isCompact_cong, supp⟩

omit [Fact p.Prime] in
theorem exists_high [Fact p.Prime] (lT : IsLev p T) (Hs : Subgroup (GA K n)) : HighSpec X T Hs :=
  ⟨highGrp p T Hs, highL p T Hs, highLeviSnd p T Hs, continuous_highLeviFst Hs, continuous_highLeviSnd Hs, fun π ψ χ hi nil _ f =>
    ⟨fun hf => ⟨fun a x => by
        rw [high_eqv X π ψ χ hi hf a x]
        simp only [highChr, MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.coe_subtype],
      lc_of_smooth hf.2.2.1, high_cpt X π ψ χ hi hf⟩, coef_of_ind X lT hi nil f⟩⟩

end ArtinAllFieldsProofs.FineGroupModule
