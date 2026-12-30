import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineDeterminant
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Finiteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
section
open scoped Matrix Pointwise Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PadicHodge PH WeilDeligneTheory WeilDeligneTheory.A
noncomputable section
namespace TotallyRealModularity.H.i
variable {l : ℕ} [Fact l.Prime] {k : Fld} {P : Ideal Zb} {s : G}
def conjugateCharacter₂ (s : G) (θ : G → (Ol l)ˣ) : G → (Ol l)ˣ := fun g => θ (s⁻¹ * g * s)
theorem res_comp (j : Qb →+* Ql l) (s : G) (γ : PadicHodge.Γ l) : res (j.comp (s : Qb →+* Qb)) γ = s⁻¹ * res j γ * s := by
  have e : ∀ y, s (res (j.comp (s : Qb →+* Qb)) γ y) = res j γ (s y) := fun y => j.injective (by
    have := res_spec (j.comp (s : Qb →+* Qb)) γ y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this
    rw [this, res_spec])
  ext y
  have := e y
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← this]
  exact (s.symm_apply_apply _).symm
theorem ind_comp (hs : s ∈ Dec P) {j : Qb →+* Ql l} (h : Ind j P) : Ind (j.comp (s : Qb →+* Qb)) P := fun x => by
  have := h (s • x)
  rw [← smul_mem_iff_of_Dec hs x, this]
  rfl
theorem pull_conjCharacter (j : Qb →+* Ql l) (s : G) (θ : G → (Ol l)ˣ) : localPullbackRep j (r1 (conjugateCharacter₂ s θ)) = localPullbackRep (j.comp (s : Qb →+* Qb)) (r1 θ) := by
  funext γ
  simp only [localPullbackRep, res_comp]
  rfl
theorem localSubgroup_comp₂ (hc : ∀ g, g ∈ loc k P ↔ s⁻¹ * g * s ∈ loc k P) (j : Qb →+* Ql l) :
    localGaloisComap (j.comp (s : Qb →+* Qb)) k P = localGaloisComap j k P := by
  ext γ
  change res _ γ ∈ loc k P ↔ res j γ ∈ loc k P
  rw [res_comp, ← hc]
theorem crystalline_conjCharacter (hs : s ∈ Dec P) (hc : ∀ g, g ∈ loc k P ↔ s⁻¹ * g * s ∈ loc k P) {θ : G → (Ol l)ˣ} (h : cris 1 l k P (r1 θ)) :
    cris 1 l k P (r1 (conjugateCharacter₂ s θ)) :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_conj (isRep_rankOne_iff_isWeilCharacter.1 h.1.2.2.2) s (fun g hg => (hc g).1 hg) fun _ _ => rfl)⟩, fun j hj => by
    rw [pull_conjCharacter, ← localSubgroup_comp₂ hc]
    exact h.2 _ (ind_comp hs hj)⟩
theorem dR_r1_cjc_comp (hs : s ∈ Dec P) (hc : ∀ g, g ∈ loc k P ↔ s⁻¹ * g * s ∈ loc k P) {θ : G → (Ol l)ˣ} {M : HodgeTateWeightFamily l}
    (h : deRhamWithHodgeTateWeights 1 l k P (r1 θ) M) : deRhamWithHodgeTateWeights 1 l k P (r1 (conjugateCharacter₂ s θ)) fun j => M (j.comp (s : Qb →+* Qb)) :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_conj (isRep_rankOne_iff_isWeilCharacter.1 h.1.2.2.2) s (fun g hg => (hc g).1 hg) fun _ _ => rfl)⟩, fun j hj => by
    rw [pull_conjCharacter, ← localSubgroup_comp₂ hc]
    exact h.2 _ (ind_comp hs hj)⟩
theorem cris_dg_of_cris_r1 {n : ℕ} {b : Fin n → G → (Ol l)ˣ} (a : LocalLiftingRing.At l k P) (h : ∀ i, cris 1 l k P (r1 (b i))) :
    cris n l k P (TensorProductLifting.dg b) := by
  refine ⟨⟨a.1, a.2.1, a.2.2, TensorProductLifting.isRep_diagonalCharacters_iff.2 fun i => isRep_rankOne_iff_isWeilCharacter.1 (h i).1.2.2.2⟩, fun j hj => ?_⟩
  have := a.1
  have o := LarsenPink.isOpen_localGaloisSubgroup hj k
  rw [WeilDeligneTheory.A.pullback_diagonal_eq_diagonal]
  exact ((local_admissibility_laws l).diag n _ _ o).1.2 fun i => by
    have := (h i).2 j hj
    rwa [WeilDeligneTheory.A.pullback_diagonal_eq_diagonal] at this
theorem deRham_diagonal {n : ℕ} {b : Fin n → G → (Ol l)ˣ} (a : LocalLiftingRing.At l k P) (c : Fin n → (Qb →+* Ql l) → ℤ)
    (h : ∀ i, deRhamWithHodgeTateWeights 1 l k P (r1 (b i)) fun j => {c i j}) : deRhamWithHodgeTateWeights n l k P (TensorProductLifting.dg b) fun j => Finset.univ.val.map fun i => c i j := by
  refine ⟨⟨a.1, a.2.1, a.2.2, TensorProductLifting.isRep_diagonalCharacters_iff.2 fun i => isRep_rankOne_iff_isWeilCharacter.1 (h i).1.2.2.2⟩, fun j hj => ?_⟩
  have := a.1
  have o := LarsenPink.isOpen_localGaloisSubgroup hj k
  rw [WeilDeligneTheory.A.pullback_diagonal_eq_diagonal]
  refine ⟨((local_admissibility_laws l).diag n _ _ o).2.1.2 fun i => ?_, ((local_admissibility_laws l).diag n _ _ o).2.2 _ _ fun i => ?_⟩
  · have := ((h i).2 j hj).1
    rwa [WeilDeligneTheory.A.pullback_diagonal_eq_diagonal] at this
  · have := (h i).2 j hj
    rw [WeilDeligneTheory.A.pullback_diagonal_eq_diagonal] at this
    exact ⟨(local_admissibility_laws l).hodgeTateOfDeRham _ _ _ this.1, this.2⟩
theorem isCharacter_of_openKernel {H : Subgroup G} {a : G → (Ol l)ˣ} (hom : IsHom H a) {N : Fld} (fN : FiniteDimensional ℚ N)
    (h : ∀ g ∈ H, g ∈ Gal N → a g = 1) : TensorProductLifting.IsCh H a := by
  refine ⟨hom, fun g₀ h₀ => ?_⟩
  have n : {g : G | g₀⁻¹ * g ∈ Gal N} ∈ 𝓝 g₀ :=
    ((isOpen_Gal N).preimage (by fun_prop : Continuous fun g : G => g₀⁻¹ * g)).mem_nhds (by simp)
  refine (continuousWithinAt_const (b := ((a g₀ : Ol l) : Ql l))).congr_of_eventuallyEq ?_ rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds n, self_mem_nhdsWithin] with g hg hH
  have e := hom g₀ h₀ _ (mul_mem (inv_mem h₀) hH)
  rw [mul_inv_cancel_left, h _ (mul_mem (inv_mem h₀) hH) hg, mul_one] at e
  rw [e]
theorem rep_tw {H : Subgroup G} {n : ℕ} {r : Rep n (Ol l)} {θ : G → (Ol l)ˣ} (hr : IsRep H r) (hθ : TensorProductLifting.IsCh H θ) :
    IsRep H (TensorProductLifting.tw r θ) := by
  have d : IsRep H (TensorProductLifting.dg fun _ : Fin n => θ) := TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hθ
  have sc : ∀ g, (TensorProductLifting.dg (fun _ : Fin n => θ) g).val = (θ g : Ol l) • 1 := fun g => by
    rw [TensorProductLifting.diagonalCharacters_val₂]
    ext i j
    by_cases e : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, e]
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · refine Units.ext ?_
    simp only [TensorProductLifting.tw, Units.val_mul, hr.1 a ha b hb, d.1 a ha b hb, sc]
    simp [mul_assoc, mul_comm, mul_left_comm, smul_smul]
  · refine ((continuous_fst.matrix_mul continuous_snd).comp_continuousOn (ContinuousOn.prodMk d.2 hr.2)).congr fun g _ => ?_
    simp [TensorProductLifting.tw, gen]
theorem det_tw (r : Rep 2 (Ol l)) (θ : G → (Ol l)ˣ) (g : G) :
    (gen (TensorProductLifting.tw r θ) g).val.det = ((θ g : Ol l) : Ql l) ^ 2 * (gen r g).val.det := by
  have e : gen (TensorProductLifting.tw r θ) g = gen (TensorProductLifting.dg fun _ : Fin 2 => θ) g * gen r g := by simp [TensorProductLifting.tw, gen]
  have e2 : (gen (TensorProductLifting.dg fun _ : Fin 2 => θ) g).val.det = ((θ g : Ol l) : Ql l) ^ 2 := by
    simp [gen, TensorProductLifting.diagonalCharacters_val₂, Matrix.det_fin_two, sq]
  rw [e, Units.val_mul, Matrix.det_mul, e2]
theorem det_conj_rep {n : ℕ} (X : GL (Fin n) (Ol l)) (r : Rep n (Ol l)) (g : G) : (gen (cj X r) g).val.det = (gen r g).val.det := by
  have e : gen (cj X r) g = Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X * gen r g *
      (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X)⁻¹ := by simp [cj, gen]
  rw [e, Units.val_mul, Units.val_mul, Matrix.det_units_conj]
theorem red_tw {n : ℕ} (r : Rep n (Ol l)) {θ : G → (Ol l)ˣ} {g : G} (h : residue (Ol l) (θ g) = 1) :
    AutomorphyLiftingStatement.red (TensorProductLifting.tw r θ) g = AutomorphyLiftingStatement.red r g := by
  have e : Matrix.GeneralLinearGroup.map (residue (Ol l)) (TensorProductLifting.dg (fun _ : Fin n => θ) g) = 1 := by
    refine Units.ext ?_
    ext i j
    by_cases c : i = j <;> simp [TensorProductLifting.diagonalCharacters_val₂, Matrix.diagonal_apply, Matrix.one_apply, c, h]
  simp [AutomorphyLiftingStatement.red, TensorProductLifting.tw, e]
end TotallyRealModularity.H.i
end
end
section
open scoped Matrix Pointwise Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PadicHodge PH WeilDeligneTheory WeilDeligneTheory.A
open PolarisedDeformation (eta)
open TotallyRealModularity.SerreNebentypus (eQ)
noncomputable section
namespace TotallyRealModularity.H.i
variable {l : ℕ} [Fact l.Prime]
local instance : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
def ew (w : G → ℤ_[l]ˣ) (g : G) : (Ol l)ˣ := integralCyclotomicCharacter₂ l g * Units.map (EllipticTateModule.zO l).toMonoidHom (w g)
theorem coe_cyclotomicTwist_padicInt (w : G → ℤ_[l]ˣ) (g : G) : ((ew w g : Ol l) : Ql l) = eQ w g := by
  simp only [ew, eQ, Units.val_mul, MulMemClass.coe_mul, coe_integralCyclotomicCharacter]
  rfl
theorem residue_cyclotomicTwist_padicInt (w : G → ℤ_[l]ˣ) (g : G) : residue (Ol l) (ew w g) = (((TotallyRealModularity.SerreNebentypus.eZ w g).val : ℕ) : kl l) := by
  have e := TotallyRealModularity.NebentypusFiniteness.residue_twistedCyclotomic₂ (E := ⊤) (ZMod.castHom (dvd_refl l) (kl l)) w g
  have e2 : (ew w g : Ol l) = Subring.inclusion (T := (Ol l).toSubring) inf_le_right (TotallyRealModularity.SerreNebentypus.eO w ⊤ g) :=
    Subtype.ext (by rw [coe_cyclotomicTwist_padicInt]; rfl)
  rw [e2]
  refine e.trans ?_
  simp
theorem res_one {x : (Ol l)ˣ} (h : ‖((x : Ol l) : Ql l) - 1‖ < 1) : residue (Ol l) x = 1 := by
  have e : residue (Ol l) ((x : Ol l) - 1) = 0 := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 fun u => by
    obtain ⟨y, hy⟩ := u
    have := (LocalLiftingRing.B.unit_norm y).1
    rw [hy] at this
    exact absurd this (by simpa using h.ne))
  rw [map_sub, map_one, sub_eq_zero] at e
  exact e
theorem localPoint_of_crystallineDeterminant (hC : CrystallineCharacterUnramQuadratic) (hD : CrystallineDeterminant) : PtI := by
  intro l _ w F P ρb R hl hI
  have hP := R.max
  have fF := R.fF
  have l2 : l ≠ 2 := by have := R.five; omega
  have Lw : LocalLiftingRing.Laws PadicHodge.D := PadicHodge.laws'
  obtain ⟨k₂, s, Y, le, fd, I, pat, hs1⟩ := shape fF hP hl R.fz hI
  obtain ⟨θc, v, rc, ⟨k', le', fd', cc⟩, dc, hv⟩ := hC l F k₂ P s fd le hP hl I.mem I.ne I.memOrInvMulMem
  obtain ⟨hρ, N₁, fN₁, hN₁⟩ := R.fz
  obtain ⟨hw, N₃, fN₃, hN₃⟩ := R.tch.fz
  have cθ : TensorProductLifting.IsCh (loc k₂ P) θc := isRep_rankOne_iff_isWeilCharacter.1 rc
  have gk : Gal k₂ ≤ Gal F := Gal_anti le
  have eqD : loc F P ⊓ Gal k₂ = loc k₂ P := by
    ext g
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, gk h.2⟩, h.2⟩⟩
  let A : Rep 2 (kl l) := cj Y ρb
  have hA : IsHom (loc F P) A := fun x hx y hy => by simp only [A, cj, hρ x hx y hy]; group
  have d0 : ∀ g ∈ loc F P, g ∈ Gal k₂ → (A g).val 0 0 ≠ 0 := fun g hg h e => by
    have := (A g).det_ne_zero
    rw [Matrix.det_fin_two, e, ((pat g hg).1 h).1] at this
    simp at this
  let au : G → (kl l)ˣ := fun g => if h : (A g).val 0 0 = 0 then 1 else Units.mk0 _ h
  have auv : ∀ g ∈ loc F P ⊓ Gal k₂, (au g : kl l) = (A g).val 0 0 := fun g hg => by
    simp only [au, dif_neg (d0 g hg.1 hg.2), Units.val_mk0]
  have auh : IsHom (loc F P ⊓ Gal k₂) au := fun x hx y hy => Units.ext (by
    rw [Units.val_mul, auv _ (mul_mem hx hy), auv x hx, auv y hy, hA x hx.1 y hy.1, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two, ((pat x hx.1).1 hx.2).1, zero_mul, add_zero])
  obtain ⟨ω, hω⟩ := TensorProductLifting.teich l
  let rd : (Ol l)ˣ →* (kl l)ˣ := Units.map (residue (Ol l)).toMonoidHom
  let κ : G → (kl l)ˣ := fun g => au g * (rd (θc g))⁻¹
  let t : G → (Ol l)ˣ := fun g => θc g * ω (κ g)
  obtain ⟨N₂, fN₂, hN₂⟩ : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ loc k₂ P, g ∈ Gal N → rd (θc g) = 1 := by
    have c1 := cθ.2 1 (one_mem _)
    have e1 : θc 1 = 1 := cθ.1.one
    rw [ContinuousWithinAt, e1] at c1
    have m : {x : Ql l | ‖x - 1‖ < 1} ∈ 𝓝 ((((1 : (Ol l)ˣ) : Ol l) : Ql l)) := by
      refine IsOpen.mem_nhds (isOpen_lt (by fun_prop) continuous_const) (by simp)
    obtain ⟨u, hu, hu'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (c1 m)
    obtain ⟨N, f, sN⟩ := LocalLiftingRing.nhds_Gal hu
    exact ⟨N, f, fun g hg h => Units.ext (res_one (hu' ⟨sN h, hg⟩))⟩
  have := fd'; have := fN₁; have := fN₂; have := fN₃
  obtain ⟨K, fK, hK, nK⟩ := exists_normal (k' ⊔ N₁ ⊔ N₂ ⊔ N₃)
  have h1 : k' ≤ K := (le_sup_left.trans (le_sup_left.trans le_sup_left)).trans hK
  have h2 : N₁ ≤ K := (le_sup_right.trans (le_sup_left.trans le_sup_left)).trans hK
  have h3 : N₂ ≤ K := (le_sup_right.trans le_sup_left).trans hK
  have h4 : N₃ ≤ K := le_sup_right.trans hK
  have kK : k₂ ≤ K := le'.trans h1
  have FK : F ≤ K := le.trans kK
  have At : LocalLiftingRing.At l K P := ⟨fK, hP, hl⟩
  have lD : ∀ g ∈ loc K P, g ∈ loc F P ⊓ Gal k₂ := fun g hg => ⟨⟨hg.1, Gal_anti FK hg.2⟩, Gal_anti kK hg.2⟩
  have κ1 : ∀ g ∈ loc K P, κ g = 1 := fun g hg => by
    have m := lD g hg
    have e1 : ρb g = 1 := hN₁ g ⟨m.1, Gal_anti h2 hg.2⟩
    have e2 : au g = 1 := Units.ext (by rw [auv g m]; simp [A, cj, e1])
    have e3 : rd (θc g) = 1 := hN₂ g (eqD ▸ m) (Gal_anti h3 hg.2)
    simp [κ, e2, e3]
  have κh : IsHom (loc F P ⊓ Gal k₂) κ := fun x hx y hy => by
    simp only [κ, auh x hx y hy, cθ.1 x (eqD ▸ hx) y (eqD ▸ hy), map_mul, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  have tch : TensorProductLifting.IsCh (loc F P ⊓ Gal k₂) t := isWeilCharacter_mul (eqD ▸ cθ) (isCharacter_of_openKernel (N := K)
    (fun x hx y hy => by simp only [κh x hx y hy, map_mul]) fK fun g hg hk => by
      rw [κ1 g ⟨hg.1.1, hk⟩, map_one])
  let T : Rep 2 (Ol l) := i2 (Gal k₂) s t
  have hT : IsRep (loc F P) T := by
    have := fd
    exact i2_rep I (isOpen_Gal k₂) tch
  have hr : ∀ g ∈ loc F P, AutomorphyLiftingStatement.red T g = A g := fun g hg => i2_red I hA pat hs1 (fun g hg => by
    have e : residue (Ol l) (θc g) = rd (θc g) := rfl
    simp only [t, Units.val_mul, map_mul, hω, e, κ]
    rw [← auv g hg]
    have := (rd (θc g)).ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp) hg
  have sD : s ∈ Dec P := I.mem.1
  have hc : ∀ g, g ∈ loc K P ↔ s⁻¹ * g * s ∈ loc K P := fun g => by
    refine ⟨fun h => ⟨(Dec P).mul_mem ((Dec P).mul_mem ((Dec P).inv_mem sD) h.1) sD, ?_⟩, fun h => ⟨?_, ?_⟩⟩
    · simpa using nK s⁻¹ g h.2
    · simpa [mul_assoc] using (Dec P).mul_mem ((Dec P).mul_mem sD h.1) ((Dec P).inv_mem sD)
    · simpa [mul_assoc] using nK s _ h.2
  have rK : IsRep (loc K P) (r1 θc) := rc.mono fun g hg => ⟨hg.1, Gal_anti kK hg.2⟩
  have cK : cris 1 l K P (r1 θc) := (Lw.res 1 l k' K P (r1 θc) (r1 θc) ⟨fd', hP, hl⟩ At
    (fun g hg => ⟨hg.1, Gal_anti h1 hg.2⟩) cc.1.2.2.2 rK ⟨1, by simp⟩).1 cc
  have dK : deRhamWithHodgeTateWeights 1 l K P (r1 θc) (fun j => {v j}) := (Lw.res 1 l k₂ K P (r1 θc) (r1 θc) ⟨fd, hP, hl⟩ At
    (fun g hg => ⟨hg.1, Gal_anti kK hg.2⟩) rc rK ⟨1, by simp⟩).2 _ dc
  let b : Fin 2 → G → (Ol l)ˣ := ![θc, conjugateCharacter₂ s θc]
  have C0 : cris 2 l K P (TensorProductLifting.dg b) := cris_dg_of_cris_r1 At fun i => by
    fin_cases i
    · exact cK
    · exact crystalline_conjCharacter sD hc cK
  have R1 := deRham_diagonal At (b := b) ![v, fun j => v (j.comp (s : Qb →+* Qb))] fun i => by
    fin_cases i
    · exact dK
    · exact dR_r1_cjc_comp sD hc dK
  have R0 : deRhamWithHodgeTateWeights 2 l K P (TensorProductLifting.dg b) (eta l 2) := (Lw.uniq 2 l K P _ _ _ At R1.1.2.2.2 R1).2 fun j hj => by
    obtain ⟨h01, hsum⟩ := hv j hj
    rcases h01 with h | h
    · have h' : v (j.comp (s : Qb →+* Qb)) = 1 := by omega
      simp [PolarisedDeformation.eta, Fin.univ_val_map, h, h', List.ofFn_succ]
    · have h' : v (j.comp (s : Qb →+* Qb)) = 0 := by omega
      simp [PolarisedDeformation.eta, Fin.univ_val_map, h, h', List.ofFn_succ, List.Perm.swap]
  have Tb : ∀ g ∈ loc K P, T g = TensorProductLifting.dg b g := fun g hg => by
    have e : T g = EllipticTateModule.TeichmullerQuadraticTwisting.dg (t g) (t (s⁻¹ * g * s)) := if_pos (lD g hg).2
    have e1 : t g = θc g := by simp [t, κ1 g hg]
    have e2 : t (s⁻¹ * g * s) = conjugateCharacter₂ s θc g := by simp [t, conjugateCharacter₂, κ1 _ ((hc g).1 hg)]
    refine Units.ext ?_
    rw [e, e1, e2, TensorProductLifting.diagonalCharacters_val₂]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [EllipticTateModule.TeichmullerQuadraticTwisting.dg, b]
  have de := hD l K P (TensorProductLifting.dg b) fK hP hl C0.1.2.2.2 C0 R0
  have hwz : TensorProductLifting.IsCh (loc F P) fun g => Units.map (EllipticTateModule.zO l).toMonoidHom (w g) :=
    isCharacter_of_openKernel (N := N₃) (fun x hx y hy => by simp only [hw x hx y hy, map_mul]) fN₃ fun g hg hk => by
      rw [hN₃ g ⟨hg, hk⟩, map_one]
  let c : G → (Ol l)ˣ := fun g => ew w g * LocalCoefficients.dt T g
  have cc' : TensorProductLifting.IsCh (loc F P) c := isWeilCharacter_mul (isWeilCharacter_mul isWeilCharacter_integralCyclotomicCharacter hwz) (LocalCoefficients.Det.isCh_dt_of_isRep hT)
  have cr : ∀ g ∈ loc F P, residue (Ol l) (c g) = 1 := fun g hg => by
    have e : residue (Ol l) (LocalCoefficients.dt T g) = (ρb g).val.det := by
      have e1 : (LocalCoefficients.dt T g : Ol l) = (T g).val.det := rfl
      have e2 : (residue (Ol l)).mapMatrix (T g).val = (A g).val := congrArg Units.val (hr g hg)
      rw [e1, RingHom.map_det, e2]
      change (Y * ρb g * Y⁻¹).val.det = _
      rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj]
    simp only [c, Units.val_mul, map_mul, residue_cyclotomicTwist_padicInt, e]
    exact R.det g hg
  obtain ⟨χ, cχ, hχ⟩ := ex_root l2 cc' cr
  have χ1 : ∀ g ∈ Ine P ⊓ Gal K, χ g = 1 := fun g hg => by
    have gl : g ∈ loc K P := ⟨Ine_le_Dec P hg.1, hg.2⟩
    have gD := (lD g gl).1
    have w1 : w g = 1 := hN₃ g ⟨gD, Gal_anti h4 hg.2⟩
    have c1 : c g = 1 := Units.ext (Subtype.ext (by
      have e := de g hg
      have e2 : ((LocalCoefficients.dt T g : Ol l) : Ql l) = (gen (TensorProductLifting.dg b) g).val.det := by
        rw [LocalCoefficients.Det.dt_coe_eq_det]; simp only [gen, Tb g gl]
      simp only [c, Units.val_mul, MulMemClass.coe_mul, e2, coe_cyclotomicTwist_padicInt]
      simpa [eQ, w1] using e))
    refine sq_inj l2 ?_ (hχ g gD).2 (by simp)
    rw [(hχ g gD).1, c1, one_pow]
  let ci : G → (Ol l)ˣ := fun g => (χ g)⁻¹
  have cci := isWeilCharacter_inv cχ
  have rσ₂ := rep_tw hT cci
  obtain ⟨X, hX⟩ := LocalLiftingRing.LiftingRingHypotheses.lift_gl Y
  let σ : Rep 2 (Ol l) := cj X⁻¹ (TensorProductLifting.tw T ci)
  have rσ : IsRep (loc F P) σ := isRep_conjRep₂ rσ₂ X⁻¹
  let a : Fin 2 → G → (Ol l)ˣ := fun i g => b i g * ci g
  have lF : loc K P ≤ loc F P := fun g hg => (lD g hg).1
  have ra : IsRep (loc K P) (TensorProductLifting.dg a) := TensorProductLifting.isRep_diagonalCharacters_iff.2 fun i =>
    isWeilCharacter_mul (TensorProductLifting.isRep_diagonalCharacters_iff.1 C0.1.2.2.2 i) ⟨fun x hx y hy => cci.1 x (lF hx) y (lF hy), cci.2.mono lF⟩
  have ai : ∀ i, ∀ g ∈ Ine P ⊓ Gal K, a i g = b i g := fun i g hg => by simp [a, ci, χ1 g hg]
  have I1 := Lw.ine 2 l K P a b At ra C0.1.2.2.2 ai C0
  have sa : ∀ g ∈ loc K P, TensorProductLifting.tw T ci g = TensorProductLifting.dg a g := fun g hg => by
    refine Units.ext ?_
    simp only [TensorProductLifting.tw, Units.val_mul, Tb g hg, TensorProductLifting.diagonalCharacters_val₂, Matrix.diagonal_mul_diagonal, a]
    congr 1
    funext i
    simp [mul_comm]
  have F2 := Lw.res 2 l K K P (TensorProductLifting.dg a) σ At At le_rfl ra (rσ.mono lF)
    ⟨Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X⁻¹, fun g hg => by
      simp [σ, cj, gen, sa g hg]⟩
  have cσ := F2.1 I1.1
  have dσ := F2.2 _ (I1.2 _ R0)
  have dF := Lw.desc 2 l F K P σ (eta l 2) ⟨fF, hP, hl⟩ At FK rσ (fun _ _ _ _ _ => rfl) cσ dσ
  refine ⟨σ, ⟨rσ, fun g hg => ?_⟩, fun g hg => ?_, fun _ => ⟨⟨K, FK, fK, cσ⟩, dF⟩, fun n => absurd hl n⟩
  · have r1 : residue (Ol l) (ci g) = 1 := by
      have e : residue (Ol l) (χ g) * residue (Ol l) (ci g) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      rwa [(hχ g hg).2, one_mul] at e
    have e1 : AutomorphyLiftingStatement.red σ g = Matrix.GeneralLinearGroup.map (residue (Ol l)) X⁻¹ * AutomorphyLiftingStatement.red (TensorProductLifting.tw T ci) g *
        (Matrix.GeneralLinearGroup.map (residue (Ol l)) X⁻¹)⁻¹ := by simp [σ, cj, AutomorphyLiftingStatement.red]
    rw [e1, red_tw T r1, hr g hg, map_inv, hX]
    simp only [A, cj]
    group
  · have gD : g ∈ loc F P := ⟨Ine_le_Dec P hg.1, hg.2⟩
    have e := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (hχ g gD).1
    simp only [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, c, Units.val_mul, MulMemClass.coe_mul, coe_cyclotomicTwist_padicInt, LocalCoefficients.Det.dt_coe_eq_det] at e
    rw [det_conj_rep, det_tw]
    have x0 : ((χ g : Ol l) : Ql l) ≠ 0 := fun z => by
      have := (LocalLiftingRing.B.unit_norm (χ g)).1
      rw [z] at this
      simp at this
    simp only [ci]
    rw [(LocalLiftingRing.B.unit_norm (χ g)).2]
    field_simp
    linear_combination -e
end TotallyRealModularity.H.i
end
end
section
noncomputable section
namespace TotallyRealModularity.H
theorem crystallineCharacterUnramQuadratic_holds₂ : CrystallineCharacterUnramQuadratic := i.crystallineCharacterUnramQuadratic_holds
theorem crDet : CrystallineDeterminant := i.crystallineDeterminant_holds
theorem localPointCrystallineDetImplication_holds : LocalPointCrystallineDetImplication := i.localPoint_of_crystallineDeterminant
end TotallyRealModularity.H
end
end
