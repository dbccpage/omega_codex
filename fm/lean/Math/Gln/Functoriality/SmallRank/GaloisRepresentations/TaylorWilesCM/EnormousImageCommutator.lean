import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.ImageIrreducibility
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.HyperplanePencilLattice
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.SolubleField
section
open scoped Matrix MatrixGroups commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule.BigImagePersistence LocalLiftingRing PolarisedDeformation
noncomputable section
namespace DerivedPatching.AdjointCohomologySL2
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
theorem residue_cyclotomic_character_eq_one {g : G} (h : g ∈ Gal (cyc l)) : rs E (integralCyclotomicChar E g) = 1 := by
  rw [TotallyRealModularity.H.qc.CocycleLattice.residue_cyclotomic_eq_residualCyclotomic, TotallyRealModularity.G.ek, TotallyRealModularity.SLTwoPerfect.eb_eq_one_of_mem_Gal_cyc h, ZMod.val_one, Nat.cast_one]
theorem ex_psi {H : Subgroup G} {ρ : Rep 2 (kl l)} (hom : IsHom H ρ) (d1 : ∀ g ∈ H, (ρ g).val.det = 1)
    (X : GL (Fin 2) (kl l)) (h1 : ∀ g ∈ H, ∃ s : Matrix (Fin 2) (Fin 2) (ZMod l), (X * ρ g * X⁻¹).val = s.map (ModularityOverCMFields.zk l))
    (h2 : ∀ s : Matrix (Fin 2) (Fin 2) (ZMod l), s.det = 1 → ∃ g ∈ H, (X * ρ g * X⁻¹).val = s.map (ModularityOverCMFields.zk l)) :
    ∃ ψ : H →* SL(2, ZMod l), Function.Surjective ψ ∧ ∀ g : H, iot l (ψ g) = X * ρ g * X⁻¹ := by
  have zm : ∀ s : Matrix (Fin 2) (Fin 2) (ZMod l), s.map (ModularityOverCMFields.zk l) = s.map (zmodCastToCharField l) := fun s => by
    ext i j; simp [ModularityOverCMFields.ResidualImageIrreducibility.zmodToResidueField_eq]
  have ex : ∀ g : H, ∃ S : SL(2, ZMod l), iot l S = X * ρ g * X⁻¹ := fun g => by
    obtain ⟨m, hm⟩ := h1 g g.2
    rw [zm] at hm
    have dm : m.det = 1 := by
      have e : (X * ρ g * X⁻¹).val.det = (ρ g).val.det := by
        rw [Units.val_mul, Units.val_mul]; exact Matrix.det_units_conj X _
      rw [hm, d1 g g.2, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at e
      exact (zmodCastToCharField l).injective (by rw [e, map_one])
    exact ⟨⟨m, dm⟩, Units.ext ((slInclusion_val_eq_map ⟨m, dm⟩).trans hm.symm)⟩
  choose t ht using ex
  have tm : ∀ a b : H, t (a * b) = t a * t b := fun a b => sl2Embedding_inj (by
    rw [map_mul, ht, ht, ht, Subgroup.coe_mul, hom a a.2 b b.2]; group)
  refine ⟨MonoidHom.mk' t tm, fun S => ?_, ht⟩
  obtain ⟨g, hg, e⟩ := h2 S.1 S.2
  refine ⟨⟨g, hg⟩, sl2Embedding_inj ?_⟩
  show iot l (t _) = _
  rw [ht]
  exact Units.ext (by rw [slInclusion_val_eq_map, ← zm]; exact e)
def cjH (H : Subgroup G) (s : G) (c1 : ∀ g ∈ H, s * g * s⁻¹ ∈ H) : H →* H where
  toFun := fun g => ⟨s * g * s⁻¹, c1 g g.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group)
theorem conj_subgroup_map_surjective {H : Subgroup G} {s : G} (c1 : ∀ g ∈ H, s * g * s⁻¹ ∈ H) (c2 : ∀ g ∈ H, s⁻¹ * g * s ∈ H) :
    Function.Surjective (cjH H s c1) := fun g =>
  ⟨⟨s⁻¹ * g * s, c2 g g.2⟩, Subtype.ext (by simp only [cjH]; simp; group)⟩
theorem conj_comm {H : Subgroup G} {t : G} (c1 : ∀ g ∈ H, t * g * t⁻¹ ∈ H) {x : G} (hx : x ∈ ⁅H, H⁆) :
    t * x * t⁻¹ ∈ ⁅H, H⁆ := by
  have : ⁅H, H⁆ ≤ (⁅H, H⁆).comap (MulAut.conj t).toMonoidHom := Subgroup.commutator_le.2 fun a ha b hb => by
    have e : t * ⁅a, b⁆ * t⁻¹ = ⁅t * a * t⁻¹, t * b * t⁻¹⁆ := by simp only [commutatorElement_def]; group
    show t * ⁅a, b⁆ * t⁻¹ ∈ ⁅H, H⁆
    rw [e]
    exact Subgroup.commutator_mem_commutator (c1 a ha) (c1 b hb)
  exact this hx
theorem comm_le (H : Subgroup G) : ⁅H, H⁆ ≤ H := Subgroup.commutator_le.2 fun a ha b hb => by
  rw [commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
theorem comm_cyc (H : Subgroup G) (n : ℕ) (h : 0 < n) : ⁅H, H⁆ ≤ Gal (cyc n) := Subgroup.commutator_le.2 fun a _ b _ => by
  rw [commutatorElement_def]
  exact TotallyRealModularity.D.p.cyc_ab h a b
theorem surjective_comp_inclusion_of_commutator_eq_top {H : Subgroup G} {Q : Type} [Group Q] (hQ : commutator Q = ⊤) (f : H →* Q) (hf : Function.Surjective f) :
    Function.Surjective (f.comp (Subgroup.inclusion (comm_le H))) := fun q => by
  have : q ∈ (commutator H).map f := by
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 hf, ← commutator_def, hQ]
    trivial
  obtain ⟨x, hx, rfl⟩ := this
  have m : x.1 ∈ ⁅H, H⁆ := by
    rw [← Subgroup.map_subtype_commutator]; exact ⟨x, hx, rfl⟩
  exact ⟨⟨x.1, m⟩, rfl⟩
theorem fixed_zero (h5 : 5 < l) {y : M2 l} (t : y.trace = 0) (h : ∀ S, conjAction₂ S y = y) : y = 0 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, y = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two y⟩
  have e1 := h (sl 1 1 0 1 (by ring))
  have e2 := h (sl 1 0 1 1 (by ring))
  rw [conjAction_sl_apply] at e1 e2
  simp only [map_one, map_zero, map_neg, Matrix.mul_fin_two] at e1 e2
  have p := congrFun (congrFun e1 0) 0
  have q := congrFun (congrFun e1 0) 1
  have r := congrFun (congrFun e2 0) 0
  have s := congrFun (congrFun e2 1) 0
  simp at p q r s
  rw [Matrix.trace_fin_two] at t
  simp at t
  have a0 : a = 0 := (mul_eq_zero.1 (show (2 : kl l) * a = 0 by linear_combination t - q - p)).resolve_left (two_ne h5)
  have d0 : d = 0 := by linear_combination t - a0
  rw [p, r, a0, d0]
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem ex_pi {k K : Type} [Field k] [Field K] (i : k →+* K) :
    ∃ π : K →+ k, (∀ a b, π (i a * b) = a * π b) ∧ ∀ a, π (i a) = a := by
  let := i.toAlgebra
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k K) (LinearMap.ker_eq_bot.2 i.injective)
  have e : ∀ a, π (i a) = a := fun a => LinearMap.congr_fun hπ a
  refine ⟨π.toAddMonoidHom, fun a b => ?_, e⟩
  show π (i a * b) = a * π b
  have : i a * b = a • b := (Algebra.smul_def a b).symm
  rw [this, map_smul, smul_eq_mul]
end DerivedPatching.AdjointCohomologySL2
end
end
section
open scoped Matrix MatrixGroups commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule.BigImagePersistence LocalLiftingRing PolarisedDeformation
noncomputable section
namespace DerivedPatching.AdjointCohomologySL2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {ρb : Rep 2 (kl l)} (D : AdjointTraceZero₂ E F ρb)
theorem val_eq {g : G} (hg : g ∈ Gal F) : (ρb g).val = (D.ρ g).val.map D.ι := by
  rw [← D.ρ_eq g hg]; rfl
theorem inv_eq {g : G} (hg : g ∈ Gal F) : (ρb g)⁻¹.val = (D.ρ g)⁻¹.val.map D.ι := by
  rw [← D.ρ_eq g hg, push, ← map_inv]; rfl
theorem ρ_mul (hom : IsHom (Gal F) ρb) {g h : G} (hg : g ∈ Gal F) (hh : h ∈ Gal F) : D.ρ (g * h) = D.ρ g * D.ρ h :=
  Units.ext (Matrix.map_injective D.ι.injective (by
    show (D.ρ (g * h)).val.map D.ι = (D.ρ g * D.ρ h).val.map D.ι
    rw [← val_eq D (mul_mem hg hh), hom g hg h hh, Units.val_mul, Units.val_mul, Matrix.map_mul, ← val_eq D hg, ← val_eq D hh]))
theorem act {g : G} (hg : g ∈ Gal F) (v : sl2 D.k) :
    (D.a g v).1.map D.ι = (ρb g).val * v.1.map D.ι * (ρb g)⁻¹.val := by
  rw [D.inn g hg, Matrix.map_mul, Matrix.map_mul, ← val_eq D hg, ← inv_eq D hg]
def tX (X : GL (Fin 2) (kl l)) (y : M2 l) : M2 l := X.val * y * X⁻¹.val
theorem tX_conj_eq_cjm {X r : GL (Fin 2) (kl l)} {S : SL(2, ZMod l)} (h : iot l S = X * r * X⁻¹) (y : M2 l) :
    tX X (r.val * y * r⁻¹.val) = conjAction₂ S (tX X y) := by
  simp only [conjAction₂, tX, h, _root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
theorem tX_injective (X : GL (Fin 2) (kl l)) {y z : M2 l} (h : tX X y = tX X z) : y = z := by
  have := congrArg (tX X⁻¹) h
  simpa [tX, Matrix.mul_assoc] using this
theorem trace_conj_action_eq (X : GL (Fin 2) (kl l)) (y : M2 l) : (tX X y).trace = y.trace := by
  rw [tX, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
theorem tr_bar {k : Type} [Field k] (i : k →+* kl l) (A : Matrix (Fin 2) (Fin 2) k) : (A.map i).trace = i A.trace := by
  simp [Matrix.trace_fin_two]
theorem sl_tr {k : Type} [Field k] (v : sl2 k) : v.1.trace = 0 := LinearMap.mem_ker.1 v.2
abbrev Hh (F : Fld) (l : ℕ) : Subgroup G := Gal F ⊓ Gal (cyc l)
abbrev CyclotomicGaloisCommutator (F : Fld) (l : ℕ) : Subgroup G := ⁅Hh F l, Hh F l⁆
structure Ok (X : GL (Fin 2) (kl l)) (ψ : Hh F l →* SL(2, ZMod l)) : Prop where
  hom : IsHom (Gal F) ρb
  e1 : ∀ g ∈ Hh F l, D.e g = 1
  d1 : ∀ g ∈ Hh F l, (ρb g).val.det = 1
  hψ : ∀ g : Hh F l, iot l (ψ g) = X * ρb g * X⁻¹
  sur : Function.Surjective ψ
def xg (x : CyclotomicGaloisCommutator F l) : Gal F := ⟨x.1, (comm_le _ x.2).1⟩
def f0 (ψ : Hh F l →* SL(2, ZMod l)) : CyclotomicGaloisCommutator F l →* SL(2, ZMod l) := ψ.comp (Subgroup.inclusion (comm_le _))
def c0 (X : GL (Fin 2) (kl l)) (c : Gal F → sl2 D.k) (x : CyclotomicGaloisCommutator F l) : M2 l := tX X ((c (xg x)).1.map D.ι)
variable {D} {X : GL (Fin 2) (kl l)} {ψ : Hh F l →* SL(2, ZMod l)}
theorem a_eq (hk : Ok D X ψ) {g : G} (hg : g ∈ Hh F l) (v : sl2 D.k) : D.a' g v = D.a g v := by
  rw [D.tw g hg.1, hk.e1 g hg, one_smul]
theorem tX_action_eq_cjm (hk : Ok D X ψ) (g : Hh F l) (v : sl2 D.k) :
    tX X ((D.a g v).1.map D.ι) = conjAction₂ (ψ g) (tX X (v.1.map D.ι)) := by
  rw [act D g.2.1, tX_conj_eq_cjm (hk.hψ g)]
theorem isCocycle_of_mem_cocycles (hk : Ok D X ψ) {c : Gal F → sl2 D.k} (hc : c ∈ GreenbergWilesCohomology.Z1 F D.a') : Coc (f0 ψ) (c0 D X c) := fun x y => by
  have e : xg (x * y) = xg x * xg y := rfl
  have m : (xg x : G) ∈ Hh F l := comm_le _ x.2
  have h := hc.1 (xg x) (xg y)
  rw [a_eq hk m] at h
  have t := tX_action_eq_cjm hk ⟨_, m⟩ (c (xg y))
  simp only [c0]
  rw [e, h]
  have : ((c (xg x) + D.a (xg x) (c (xg y))).1).map D.ι = (c (xg x)).1.map D.ι + (D.a (xg x) (c (xg y))).1.map D.ι := by
    ext i j; simp
  rw [this, show ∀ a b, tX X (a + b) = tX X a + tX X b from fun a b => by simp [tX, Matrix.mul_add, Matrix.add_mul], t]
  rfl
theorem tr0 (c : Gal F → sl2 D.k) (x : CyclotomicGaloisCommutator F l) : (c0 D X c x).trace = 0 := by
  rw [c0, trace_conj_action_eq, tr_bar, sl_tr, map_zero]
theorem hasDistinctEigenvalues_of_not_mem (hk : Ok D X ψ) (g : Hh F l) (h : ψ g ∉ bd l) : DerivedPatching.HasDistinctEigenvalues (D.ρ g) := fun e => by
  have tt : (iot l (ψ g)).val.trace = (ρb g).val.trace := by
    rw [hk.hψ g, Units.val_mul, Units.val_mul]; exact Matrix.trace_units_conj X _
  have d : D.ι (D.ρ g).val.det = 1 := by
    have := RingHom.map_det D.ι (D.ρ g).val
    rw [RingHom.mapMatrix_apply, ← val_eq D g.2.1, hk.d1 g g.2] at this
    exact this
  have t2 : D.ι (D.ρ g).val.trace = zmodCastToCharField l (ψ g).1.trace := by
    rw [← trace_slInclusion, tt, val_eq D g.2.1, tr_bar]
  refine bd_tr h ((zmodCastToCharField l).injective ?_)
  have := congrArg D.ι e
  rw [map_pow, t2, map_mul, d, map_ofNat, mul_one] at this
  rw [map_pow, this, map_ofNat]
theorem tr_out (hk : Ok D X ψ) (g : Hh F l) (v : sl2 D.k) (h : ((iot l (ψ g)).val * tX X (v.1.map D.ι)).trace ≠ 0) :
    ((D.ρ g).val * v.1).trace ≠ 0 := fun e => h (by
  have : (iot l (ψ g)).val * tX X (v.1.map D.ι) = tX X ((ρb g).val * v.1.map D.ι) := by
    simp only [hk.hψ g, tX, Units.val_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
  rw [this, trace_conj_action_eq, val_eq D g.2.1, ← Matrix.map_mul, tr_bar, e, map_zero])
end DerivedPatching.AdjointCohomologySL2
end
end
section
open scoped Matrix MatrixGroups commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule.BigImagePersistence LocalLiftingRing PolarisedDeformation
noncomputable section
namespace DerivedPatching.AdjointCohomologySL2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {ρb : Rep 2 (kl l)} {D : AdjointTraceZero₂ E F ρb}
  {X : GL (Fin 2) (kl l)} {ψ : Hh F l →* SL(2, ZMod l)}
section
variable {k K : Type} [Field k] [Field K] {i : k →+* K} {π : K →+ k} (p1 : ∀ a b, π (i a * b) = a * π b)
include p1
theorem pl (A : Matrix (Fin 2) (Fin 2) k) (Y : Matrix (Fin 2) (Fin 2) K) : (A.map i * Y).map π = A * Y.map π := by
  ext a b; simp [Matrix.mul_apply, Fin.sum_univ_two, p1]
theorem pr (A : Matrix (Fin 2) (Fin 2) k) (Y : Matrix (Fin 2) (Fin 2) K) : (Y * A.map i).map π = Y.map π * A := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add, mul_comm (Y _ _), p1]
  ring
end
theorem desc (h5 : 5 < l) (hk : Ok D X ψ) (c : Gal F → sl2 D.k) (M : M2 l)
    (hM : ∀ x, c0 D X c x = conjAction₂ (f0 ψ x) M - M) : ∃ m, ∀ x : CyclotomicGaloisCommutator F l, c (xg x) = D.a' (xg x) m - m := by
  obtain ⟨π, p1, p2⟩ := ex_pi D.ι
  let M₁ : M2 l := X⁻¹.val * M * X.val
  have tM : tX X M₁ = M := by simp [tX, M₁, Matrix.mul_assoc]
  let m₂ : Matrix (Fin 2) (Fin 2) D.k := M₁.map π
  have two : (2 : D.k) ≠ 0 := fun e => two_ne h5 (by rw [← map_ofNat D.ι 2, e, map_zero])
  let t : D.k := m₂.trace / 2
  let m : sl2 D.k := ⟨m₂ - t • 1, LinearMap.mem_ker.2 (by
    show (m₂ - t • 1).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
    simp [t]
    field_simp
    ring)⟩
  refine ⟨m, fun x => ?_⟩
  have mx : ((xg x : Gal F) : G) ∈ Hh F l := comm_le _ x.2
  have hg := mx.1
  have tsub : ∀ a b, tX X (a - b) = tX X a - tX X b := fun a b => by simp [tX, Matrix.mul_sub, Matrix.sub_mul]
  have h0 : (c (xg x)).1.map D.ι = (ρb (xg x)).val * M₁ * (ρb (xg x))⁻¹.val - M₁ := tX_injective X (by
    have := hM x
    rw [tsub, tX_conj_eq_cjm (hk.hψ ⟨_, mx⟩), tM]
    exact this)
  have h1 : (c (xg x)).1.map D.ι * (ρb (xg x)).val = (ρb (xg x)).val * M₁ - M₁ * (ρb (xg x)).val := by
    rw [h0, Matrix.sub_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have h2 : (c (xg x)).1 * (D.ρ (xg x)).val = (D.ρ (xg x)).val * m₂ - m₂ * (D.ρ (xg x)).val := by
    rw [val_eq D hg, ← Matrix.map_mul] at h1
    have := congrArg (fun Y => Y.map π) h1
    have sb : ∀ a b : M2 l, (a - b).map π = a.map π - b.map π := fun a b => by ext; simp
    simp only [sb, pl p1, pr p1] at this
    rw [← this]
    ext a b
    show _ = π (D.ι _)
    rw [p2]
  have ri : (D.ρ (xg x)).val * (D.ρ (xg x))⁻¹.val = 1 := Units.mul_inv _
  have e1 : (c (xg x)).1 = ((D.ρ (xg x)).val * m₂ - m₂ * (D.ρ (xg x)).val) * (D.ρ (xg x))⁻¹.val := by
    rw [← h2, Matrix.mul_assoc, ri, Matrix.mul_one]
  apply Subtype.ext
  rw [a_eq hk mx]
  show (c (xg x)).1 = (D.a (xg x) m).1 - (m₂ - t • 1)
  rw [D.inn _ hg]
  show _ = (D.ρ (xg x)).val * (m₂ - t • 1) * (D.ρ (xg x))⁻¹.val - (m₂ - t • 1)
  rw [e1, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc m₂, ri]
  simp [Matrix.mul_assoc]
theorem fix (hk : Ok D X ψ) (hN : ∀ g ∈ Gal F, ∀ x ∈ CyclotomicGaloisCommutator F l, g * x * g⁻¹ ∈ CyclotomicGaloisCommutator F l) {c : Gal F → sl2 D.k}
    (hc : c ∈ GreenbergWilesCohomology.Z1 F D.a') {m : sl2 D.k} (hm : ∀ x : CyclotomicGaloisCommutator F l, c (xg x) = D.a' (xg x) m - m) (g : Gal F) (x' : CyclotomicGaloisCommutator F l) :
    D.a (xg x') (c g - D.a' g m + m) = c g - D.a' g m + m := by
  let x : CyclotomicGaloisCommutator F l := ⟨(g⁻¹ : Gal F).1 * x'.1 * ((g⁻¹ : Gal F).1)⁻¹, hN _ (g⁻¹).2 _ x'.2⟩
  have mh : ((xg x : Gal F) : G) ∈ Hh F l := comm_le _ x.2
  have mh' : ((xg x' : Gal F) : G) ∈ Hh F l := comm_le _ x'.2
  have hgx : g * xg x = xg x' * g := Subtype.ext (by simp [xg, x]; group)
  have e1 := hc.1 g (xg x)
  have e2 := hc.1 (xg x') g
  rw [hgx, e2, hm x, hm x', a_eq hk mh, a_eq hk mh', a_eq hk mh', map_sub] at e1
  have hρ : D.ρ g * D.ρ (xg x) = D.ρ (xg x') * D.ρ g := by
    rw [← ρ_mul D hk.hom g.2 mh.1, ← ρ_mul D hk.hom mh'.1 g.2]
    exact congrArg (fun y : Gal F => D.ρ y) hgx
  have cm : D.a' g (D.a (xg x) m) = D.a (xg x') (D.a' g m) := by
    rw [D.tw _ g.2, D.tw _ g.2, map_smul]
    congr 1
    apply Subtype.ext
    rw [D.inn _ g.2, D.inn _ mh.1, D.inn _ mh'.1, D.inn _ g.2]
    have key : ∀ P Q : GL (Fin 2) D.k, P = Q → P.val * m.1 * P⁻¹.val = Q.val * m.1 * Q⁻¹.val := by
      rintro P _ rfl; rfl
    simpa only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc] using key _ _ hρ
  rw [cm] at e1
  rw [map_add, map_sub]
  have := sub_eq_zero.2 e1
  apply sub_eq_zero.1
  rw [← this]
  abel
theorem van (h5 : 5 < l) (hk : Ok D X ψ) (hN : ∀ g ∈ Gal F, ∀ x ∈ CyclotomicGaloisCommutator F l, g * x * g⁻¹ ∈ CyclotomicGaloisCommutator F l) {c : Gal F → sl2 D.k}
    (hc : c ∈ GreenbergWilesCohomology.Z1 F D.a') {m : sl2 D.k} (hm : ∀ x : CyclotomicGaloisCommutator F l, c (xg x) = D.a' (xg x) m - m) (g : Gal F) :
    c g = D.a' g m - m := by
  have hz : tX X ((c g - D.a' g m + m).1.map D.ι) = 0 := fixed_zero h5 (by rw [trace_conj_action_eq, tr_bar, sl_tr, map_zero]) fun S => by
    obtain ⟨x', rfl⟩ := surjective_comp_inclusion_of_commutator_eq_top (ModularityOverCMFields.ResidualHypothesesTransfer.sl_perfect h5) ψ hk.sur S
    have t := tX_action_eq_cjm hk ⟨(xg x' : G), comm_le _ x'.2⟩ (c g - D.a' g m + m)
    have f := fix hk hN hc hm g x'
    simp only at t
    rw [f] at t
    exact t.symm
  have v0 : c g - D.a' g m + m = 0 := Subtype.ext (Matrix.map_injective D.ι.injective (tX_injective X (by
    refine hz.trans ?_
    simp [tX])))
  have : c g = (c g - D.a' g m + m) + (D.a' g m - m) := by abel
  rw [this, v0, zero_add]
theorem small (hl : 11 < l) : 2 * (bd l).card < Nat.card SL(2, ZMod l) := by
  have a := bd_card (l := l)
  have b := ModularityOverCMFields.ResidualHypothesesTransfer.sl_card_ge (l := l)
  have : 9 * l ^ 2 ≤ (l - 1) * l ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have : 0 < l ^ 2 := by have := (Fact.out : l.Prime).pos; positivity
  omega
theorem fin_k (fd : FiniteDimensional ℚ_[l] E) (D : AdjointTraceZero₂ E F ρb) : Finite D.k :=
  have := (oEx l E fd).1
  Finite.of_injective (fun x : D.k => (⟨D.ι x, D.rng ▸ ⟨x, rfl⟩⟩ : (rs E).range)) fun _ _ e =>
    D.ι.injective (congrArg Subtype.val e)
end DerivedPatching.AdjointCohomologySL2
namespace DerivedPatching
open AdjointCohomologySL2 in
theorem G.enormous_image_commutator : G.EnA := by
  intro l _ E F T ρb D hR h11 ⟨X, h1, h2⟩
  have h5 : 5 < l := hR.big
  have hom : IsHom (Gal F) ρb := hR.ovr.1
  have d1 : ∀ g ∈ Hh F l, (ρb g).val.det = 1 := fun g hg => by
    have := hR.det g hg.1
    rwa [residue_cyclotomic_character_eq_one hg.2, one_mul] at this
  obtain ⟨ψ, sψ, hψ⟩ := ex_psi (H := Hh F l) (ρ := ρb) (fun a ha b hb => hom a ha.1 b hb.1) d1 X h1 h2
  have hk : Ok D X ψ := ⟨hom, fun g hg => D.ι.injective (by rw [D.e_eq, residue_cyclotomic_character_eq_one hg.2, map_one]), d1, hψ, sψ⟩
  have nH : ∀ t ∈ Gal F, ∀ g ∈ Hh F l, t * g * t⁻¹ ∈ Hh F l := fun t ht g hg =>
    Subgroup.mem_inf.2 ⟨(Gal F).mul_mem ((Gal F).mul_mem ht hg.1) ((Gal F).inv_mem ht), PolarisedDeformation.hf.normal_cyclotomicField l t g hg.2⟩
  have hN : ∀ g ∈ Gal F, ∀ x ∈ CyclotomicGaloisCommutator F l, g * x * g⁻¹ ∈ CyclotomicGaloisCommutator F l := fun g hg x hx => conj_comm (nH g hg) hx
  refine fun N s ⟨s1, s2⟩ => ?_
  have le : Gal F ≤ Gal (kp F) := fun g hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (hR.cm.le hx)
  have si : s⁻¹ ∉ Gal F := fun e => s2 (by simpa using inv_mem e)
  have cF : ∀ g ∈ Gal F, s * g * s⁻¹ ∈ Gal F := fun g hg =>
    hR.cm.two _ (mul_mem s1 (le hg)) _ (inv_mem s1) (fun e => s2 (by simpa using mul_mem e (inv_mem hg))) si
  have cF' : ∀ g ∈ Gal F, s⁻¹ * g * s ∈ Gal F := fun g hg =>
    hR.cm.two _ (mul_mem (inv_mem s1) (le hg)) _ s1 (fun e => si (by simpa using mul_mem e (inv_mem hg))) s2
  have c1 : ∀ g ∈ Hh F l, s * g * s⁻¹ ∈ Hh F l := fun g hg => ⟨cF g hg.1, PolarisedDeformation.hf.normal_cyclotomicField l s g hg.2⟩
  have c2 : ∀ g ∈ Hh F l, s⁻¹ * g * s ∈ Hh F l := fun g hg => ⟨cF' g hg.1, by
    simpa using PolarisedDeformation.hf.normal_cyclotomicField l s⁻¹ g hg.2⟩
  let f₂ : CyclotomicGaloisCommutator F l →* SL(2, ZMod l) := (ψ.comp (cjH _ s c1)).comp (Subgroup.inclusion (AdjointCohomologySL2.comm_le _))
  have s₁ : Function.Surjective (f0 ψ) := surjective_comp_inclusion_of_commutator_eq_top (ModularityOverCMFields.ResidualHypothesesTransfer.sl_perfect h5) ψ sψ
  have s₂ : Function.Surjective f₂ := surjective_comp_inclusion_of_commutator_eq_top (ModularityOverCMFields.ResidualHypothesesTransfer.sl_perfect h5) _ (sψ.comp (conj_subgroup_map_surjective c1 c2))
  have pos : 0 < l ^ N := pow_pos (Fact.out : l.Prime).pos N
  have t1 : ∀ x : CyclotomicGaloisCommutator F l, f0 ψ x ∉ bd l → HasDistinctEigenvalues (D.ρ x.1) := fun x h => hasDistinctEigenvalues_of_not_mem hk ⟨x.1, AdjointCohomologySL2.comm_le _ x.2⟩ h
  have t2 : ∀ x : CyclotomicGaloisCommutator F l, f₂ x ∉ bd l → HasDistinctEigenvalues (D.ρ (s * x.1 * s⁻¹)) := fun x h =>
    hasDistinctEigenvalues_of_not_mem hk (cjH _ s c1 ⟨x.1, AdjointCohomologySL2.comm_le _ x.2⟩) h
  refine ⟨?_, fun c hc hn => ?_⟩
  · obtain ⟨x, a, b⟩ := ModularityOverCMFields.ResidualHypothesesTransfer.avoid (f0 ψ) f₂ s₁ s₂ (bd l) (bd l) (small h11) (small h11)
    exact ⟨x.1, ⟨(AdjointCohomologySL2.comm_le _ x.2).1, comm_cyc _ _ pos x.2⟩, t1 x a, t2 x b⟩
  have fk := fin_k hR.fd D
  by_cases h0 : ∃ τ, f0 ψ τ = 1 ∧ c0 D X c τ ≠ 0
  · have hf : Finite (Set.range (c0 D X c)) :=
      ((Set.finite_range fun v : sl2 D.k => tX X (v.1.map D.ι)).subset (by
        rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)).to_subtype
    obtain ⟨x, a, b, d⟩ := core h11 (φ' := f₂) (isCocycle_of_mem_cocycles hk hc) s₁ s₂ (tr0 c) hf h0
    exact ⟨xg x, comm_cyc _ _ pos x.2, t1 x a, t2 x b, tr_out hk ⟨x.1, AdjointCohomologySL2.comm_le _ x.2⟩ _ d⟩
  · push Not at h0
    obtain ⟨M, hM⟩ := cob h5 (isCocycle_of_mem_cocycles hk hc) s₁ (tr0 c) h0
    obtain ⟨m, hm⟩ := desc h5 hk c M hM
    exact absurd ⟨m, van h5 hk hN hc hm⟩ hn
end DerivedPatching
end
end
