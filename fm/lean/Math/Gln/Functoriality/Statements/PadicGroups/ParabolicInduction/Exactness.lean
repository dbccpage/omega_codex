import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Fsp
open SymplecticTransfer
section avg
variable {H X Z : Type} [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup Z] [Module ℂ Z]
theorem avgFix (ρ : H →* Module.End ℂ X) (y : X) (hf : (Set.range fun h => ρ h y).Finite) (T : X →ₗ[ℂ] Z) (z : Z)
    (hT : ∀ h, T (ρ h y) = z) : ∃ y', (∀ h, ρ h y' = y') ∧ T y' = z := by
  have hm : ∀ o, o ∈ hf.toFinset ↔ ∃ h, ρ h y = o := fun o => by simp
  have hc : (hf.toFinset.card : ℂ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.2 ⟨_, (hm _).2 ⟨1, rfl⟩⟩
  have e : ∀ a b x, ρ a (ρ b x) = ρ (a * b) x := fun a b x => by rw [map_mul]; rfl
  refine ⟨(hf.toFinset.card : ℂ)⁻¹ • ∑ o ∈ hf.toFinset, o, fun h => ?_, ?_⟩
  · rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_nbij' (fun o => ρ h o) (fun o => ρ h⁻¹ o) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro o ho; obtain ⟨a, rfl⟩ := (hm o).1 ho; exact (hm _).2 ⟨_, (e _ _ _).symm⟩
    · intro o ho; obtain ⟨a, rfl⟩ := (hm o).1 ho; exact (hm _).2 ⟨_, (e _ _ _).symm⟩
    · intro o _; simp [e]
    · intro o _; simp [e]
  · rw [map_smul, map_sum, Finset.sum_congr rfl (g := fun _ => z) fun o ho => by
      obtain ⟨a, rfl⟩ := (hm o).1 ho; exact hT a]
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
theorem coords {S : Set X} (hS : S.Finite) : ∃ (s : ℕ) (l : Fin s → X →ₗ[ℂ] ℂ) (y : Fin s → X),
    ∀ w ∈ S, w = ∑ t, l t w • y t := by
  haveI := FiniteDimensional.span_of_finite ℂ hS
  let W := Submodule.span ℂ S
  let b := Module.finBasis ℂ W
  choose l hl using fun t => LinearMap.exists_extend (b.coord t)
  refine ⟨_, l, fun t => (b t).1, fun w hw => ?_⟩
  have := congrArg Subtype.val (b.sum_repr ⟨w, Submodule.subset_span hw⟩)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
  conv_lhs => rw [← this]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  exact (LinearMap.congr_fun (hl t) ⟨w, Submodule.subset_span hw⟩).symm
end avg
theorem finOn {G X : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] {f : G → X} (hf : FSmooth f) {C : Set G}
    (hC : IsCompact C) : (f '' C).Finite := by
  haveI : CompactSpace C := isCompact_iff_compactSpace.1 hC
  rw [Set.image_eq_range]
  exact (hf.isLocallyConstant.comp_continuous continuous_subtype_val).range_finite
section ind
variable {G Y Z : Type} [Group G] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z] {P : Subgroup G}
def Eqv (ρ : P →* Module.End ℂ Y) (F : G → Y) : Prop := ∀ (p : P) g, F (p * g) = ρ p (F g)
def cell (P J : Subgroup G) (x : G) : Set G := {g | ∃ p : P, ∃ j ∈ J, g = p * x * j}
theorem cell_self (J : Subgroup G) (x : G) : x ∈ cell P J x := ⟨1, 1, J.one_mem, by simp⟩
theorem cell_mul {J : Subgroup G} (x : G) (p : P) {j} (hj : j ∈ J) : cell P J (p * x * j) = cell P J x := by
  ext g
  constructor
  · rintro ⟨q, i, hi, rfl⟩
    exact ⟨q * p, j * i, J.mul_mem hj hi, by simp [mul_assoc]⟩
  · rintro ⟨q, i, hi, rfl⟩
    exact ⟨q * p⁻¹, j⁻¹ * i, J.mul_mem (J.inv_mem hj) hi, by simp [mul_assoc]⟩
theorem cell_mem {J : Subgroup G} {x g : G} : g ∈ cell P J x ↔ cell P J g = cell P J x :=
  ⟨by rintro ⟨p, j, hj, rfl⟩; exact cell_mul x p hj, fun e => e ▸ cell_self J g⟩
theorem bump (ρ : P →* Module.End ℂ Y) (J : Subgroup G) (x : G) (y : Y)
    (hy : ∀ p : P, x⁻¹ * p * x ∈ J → ρ p y = y) : ∃ F : G → Y, Eqv ρ F ∧ (∀ j ∈ J, rt j F = F) ∧
    (∀ (p : P), ∀ j ∈ J, F (p * x * j) = ρ p y) ∧ ∀ g ∉ cell P J x, F g = 0 := by
  let F : G → Y := fun g => if h : g ∈ cell P J x then ρ h.choose y else 0
  have h0 : ∀ g ∉ cell P J x, F g = 0 := fun g h => dif_neg h
  have h1 : ∀ (p : P), ∀ j ∈ J, F (p * x * j) = ρ p y := fun p j hj => by
    have h : ↑p * x * j ∈ cell P J x := ⟨p, j, hj, rfl⟩
    obtain ⟨j', hj', e⟩ := h.choose_spec
    rw [show F _ = ρ h.choose y from dif_pos h]
    generalize h.choose = q at e
    have : ρ (p⁻¹ * q) y = y := hy _ (by
      have : x⁻¹ * ↑(p⁻¹ * q) * x = j * j'⁻¹ := by
        have : (q : G) = p * x * j * j'⁻¹ * x⁻¹ := by rw [e]; group
        rw [Subgroup.coe_mul, this, Subgroup.coe_inv]; group
      rw [this]; exact J.mul_mem hj (J.inv_mem hj'))
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul]
    simp
  refine ⟨F, fun p g => ?_, fun j hj => funext fun g => ?_, h1, h0⟩
  · by_cases h : g ∈ cell P J x
    · obtain ⟨q, j, hj, rfl⟩ := h
      rw [h1 q j hj, ← Module.End.mul_apply, ← map_mul, ← h1 _ j hj]; simp [mul_assoc]
    · rw [h0 g h, map_zero, h0]
      rw [cell_mem] at h ⊢
      rwa [← cell_mul g p J.one_mem, mul_one] at h
  · by_cases h : g ∈ cell P J x
    · obtain ⟨q, j', hj', rfl⟩ := h
      rw [rightTranslate_apply₂, h1 q j' hj', mul_assoc, h1 q _ (J.mul_mem hj' hj)]
    · rw [rightTranslate_apply₂, h0 g h, h0]
      rw [cell_mem] at h ⊢
      rwa [← cell_mul g 1 hj, Subgroup.coe_one, one_mul] at h
variable [TopologicalSpace G] [ContinuousMul G]
def lifts (ρ : P →* Module.End ℂ Y) (𝒯 : Set (Y →ₗ[ℂ] Z)) : Submodule ℂ (G → Z) :=
  Submodule.span ℂ {Φ | ∃ T ∈ 𝒯, ∃ F : G → Y, FSmooth F ∧ Eqv ρ F ∧ Φ = T ∘ F}
theorem oneCell (ρ : P →* Module.End ℂ Y) (τ : P →* Module.End ℂ Z) (C J : Subgroup G) (hJ : IsOpen (J : Set G)) (hJC : J ≤ C)
    (hfin : ∀ y, {w | ∃ p : P, p.1 ∈ C ∧ ρ p y = w}.Finite) (𝒯 : Set (Y →ₗ[ℂ] Z))
    (hT : ∀ T ∈ 𝒯, ∀ p y, T (ρ p y) = τ p (T y)) (Ψ : G → Z) (hΨ : Eqv τ Ψ) (hΨJ : ∀ j ∈ J, rt j Ψ = Ψ)
    (x : G) (hx : x ∈ C) (hs : Ψ x ∈ Submodule.span ℂ {z | ∃ T ∈ 𝒯, ∃ y, z = T y}) :
    (cell P J x).indicator Ψ ∈ lifts ρ 𝒯 := by
  obtain ⟨s, c, z, e⟩ := Submodule.mem_span_set'.1 hs
  choose T hTm y hy using fun b => (z b).2
  let H : Subgroup P := J.comap (((MulAut.conj x⁻¹).toMonoidHom).comp P.subtype)
  have hH : ∀ p : P, p ∈ H ↔ x⁻¹ * p * x ∈ J := fun p => by simp [H]
  let ρ' : H →* Module.End ℂ (Fin s → Y) :=
    { toFun := fun h => LinearMap.compLeft (ρ h.1) (Fin s)
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have eΨ : ∀ (p : P), ∀ j ∈ J, Ψ (p * x * j) = τ p (Ψ x) := fun p j hj => by
    rw [← hΨ p x]; exact congrFun (hΨJ j hj) _
  obtain ⟨y', h1, h2⟩ := avgFix ρ' (fun b => c b • y b) (by
      refine (Set.Finite.pi' fun b => hfin (c b • y b)).subset ?_
      rintro _ ⟨h, rfl⟩ b
      refine ⟨h.1, ?_, rfl⟩
      have := C.mul_mem (C.mul_mem hx (hJC ((hH _).1 h.2))) (C.inv_mem hx)
      simpa [mul_assoc] using this) (∑ b, (T b).comp (LinearMap.proj b)) (Ψ x) (fun h => by
      have : τ h.1 (Ψ x) = Ψ x := by
        rw [← eΨ h.1 _ (J.inv_mem ((hH _).1 h.2))]; congr 1; group
      rw [← this]
      conv_rhs => rw [← e]
      rw [LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hy b, ← map_smul, ← hT _ (hTm b)]; rfl)
  choose F f1 f2 f3 f4 using fun b => bump ρ J x (y' b) fun p hp => congrFun (h1 ⟨p, (hH p).2 hp⟩) b
  have : (cell P J x).indicator Ψ = ∑ b, T b ∘ F b := by
    funext g
    rw [Finset.sum_apply]
    by_cases h : g ∈ cell P J x
    · rw [Set.indicator_of_mem h]
      obtain ⟨p, j, hj, rfl⟩ := h
      rw [eΨ p j hj, ← h2, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Function.comp, f3 b p j hj, hT _ (hTm b)]; rfl
    · rw [Set.indicator_of_notMem h]
      simp [fun b => f4 b g h]
  rw [this]
  exact Submodule.sum_mem _ fun b _ => Submodule.subset_span
    ⟨T b, hTm b, F b, smooth_iff_exists_open_subgroup.2 ⟨J, hJ, f2 b⟩, f1 b, rfl⟩
theorem lift_all (ρ : P →* Module.End ℂ Y) (τ : P →* Module.End ℂ Z) (C : Subgroup G) (hCo : IsOpen (C : Set G))
    (hCc : IsCompact (C : Set G)) (hIw : ∀ g, ∃ p : P, ∃ c ∈ C, g = p * c)
    (hfin : ∀ y, {w | ∃ p : P, p.1 ∈ C ∧ ρ p y = w}.Finite) (𝒯 : Set (Y →ₗ[ℂ] Z))
    (hT : ∀ T ∈ 𝒯, ∀ p y, T (ρ p y) = τ p (T y)) (Ψ : G → Z) (hΨ : Eqv τ Ψ) (hs : FSmooth Ψ)
    (hsp : ∀ x ∈ C, Ψ x ∈ Submodule.span ℂ {z | ∃ T ∈ 𝒯, ∃ y, z = T y}) : Ψ ∈ lifts ρ 𝒯 := by
  let J := stab Ψ ⊓ C
  have hJ : IsOpen (J : Set G) := IsOpen.inter hs hCo
  have hf : (cell P J '' C).Finite := finOn (smooth_iff_exists_open_subgroup.2 ⟨J, hJ, fun j hj => funext fun g => by
    simpa using cell_mul g (1 : P) hj⟩) hCc
  have : Ψ = ∑ D ∈ hf.toFinset, D.indicator Ψ := by
    funext g
    obtain ⟨p, c, hc, e⟩ := hIw g
    have e1 : cell P J g = cell P J c := by rw [e, ← cell_mul c p J.one_mem, mul_one]
    rw [Finset.sum_apply, Finset.sum_eq_single (cell P J g), Set.indicator_of_mem (cell_self J g)]
    · intro D hD hne
      obtain ⟨x, -, rfl⟩ := (hf.mem_toFinset).1 hD
      exact Set.indicator_of_notMem (fun h => hne (cell_mem.1 h).symm) _
    · intro h; exact absurd (hf.mem_toFinset.2 ⟨c, hc, e1.symm⟩) h
  rw [this]
  refine Submodule.sum_mem _ fun D hD => ?_
  obtain ⟨x, hx, rfl⟩ := (hf.mem_toFinset).1 hD
  exact oneCell ρ τ C J hJ inf_le_right hfin 𝒯 hT Ψ hΨ (fun j hj => hj.1) x hx (hsp x hx)
end ind
end InducedModule.Fsp
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Fsp
open SymplecticTransfer (rt FSmooth rtL)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin')
open RamanujanSelberg (GK Pl)
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
section alg
variable {r : ℕ} {m : Fin r → ℕ} (h : ∀ i, 0 < m i) {A : Type} [CommRing A]
def rx (i : Fin r) : GL ((blks h).B i) A →* GL (Fin (m i)) A :=
  Units.map (Matrix.reindexAlgEquiv A A (blockOrderIso h i).symm.toEquiv).toMulEquiv.toMonoidHom
theorem reindexBlock_val_apply (i) (l : GL ((blks h).B i) A) (a b) : (rx h i l).val a b = l.val (blockOrderIso h i a) (blockOrderIso h i b) := rfl
theorem det_reindexBlock (i) (l : GL ((blks h).B i) A) : (rx h i l).val.det = l.val.det :=
  Matrix.det_reindexAlgEquiv A A (blockOrderIso h i).symm.toEquiv l.val
theorem inParabolic_iff_levi (l : ∀ i, GL ((blks h).B i) A) (p) : (blks h).HasLeviComponent l p ↔ HasLeviBlocks p fun i => rx h i (l i) := by
  refine and_congr ⟨fun c a b e => c a b e, fun c a b e => c e⟩ ⟨fun c i a b => c i (blockOrderIso h i a) (blockOrderIso h i b), fun c i a b => ?_⟩
  obtain ⟨a, rfl⟩ := (blockOrderIso h i).surjective a
  obtain ⟨b, rfl⟩ := (blockOrderIso h i).surjective b
  exact c i a b
theorem levi_uniq {p : GL (Fin (∑ i, m i)) A} {y y' : ∀ i, GL (Fin (m i)) A} (c : HasLeviBlocks p y) (c' : HasLeviBlocks p y') : y = y' :=
  funext fun i => Units.ext (Matrix.ext fun a b => (c.2 i a b).symm.trans (c'.2 i a b))
theorem exists_inParabolic_of_levi {p : GL (Fin (∑ i, m i)) A} {y : ∀ i, GL (Fin (m i)) A} (c : HasLeviBlocks p y) : ∃ l, (blks h).HasLeviComponent l p :=
  SymplecticTransfer.Blocks.exists_hasLeviComponent fun a b e => c.1 e
def par (A : Type) [CommRing A] : Subgroup (GL (Fin (∑ i, m i)) A) where
  carrier := {p | ∃ l, (blks h).HasLeviComponent l p}
  one_mem' := ⟨_, SymplecticTransfer.Blocks.HasLeviComponent.one⟩
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩
  inv_mem' := fun ⟨_, a⟩ => ⟨_, a.inv⟩
def lev : par h A →* ∀ i, GL (Fin (m i)) A := MonoidHom.mk' (fun p i => rx h i (p.2.choose i)) fun p q => by
  have := (p * q).2.choose_spec.unique (p.2.choose_spec.mul q.2.choose_spec)
  funext i
  rw [this, Pi.mul_apply, map_mul]; rfl
theorem lev_spec (p : par h A) : HasLeviBlocks p.1 (lev h p) := (inParabolic_iff_levi h _ _).1 p.2.choose_spec
theorem card_blk (q : Fin r → Prop) [DecidablePred q] [DecidablePred fun a => q ((blks h).blk a)] :
    (Finset.univ.filter fun a => q ((blks h).blk a)).card = ∑ j with q j, m j := by
  rw [Finset.card_filter, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases c : q j <;> simp [c]
theorem rho_eq (i : Fin r) : (blks h).rho i = (rho m i : ℂ) := by
  rw [SymplecticTransfer.Blocks.rho, card_blk h (fun j => i < j), card_blk h (fun j => j < i), rho]
  push_cast; rfl
end alg
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} (π : ∀ i, Cusp K (Fin (m i)))
  (h : ∀ i, 0 < m i) (v : Pl K)
abbrev LocalLevi (m : Fin r → ℕ) := ∀ i, GLv (Fin (m i)) v
def localLeviEmbedding : LocalLevi v m →* AdelicLevi K m := MonoidHom.mk' (fun y i => finitePlaceEmbeddingGL v (y i)) fun a b => funext fun i => map_mul _ _ _
theorem localLeviEmbedding_apply (y : LocalLevi v m) (i) : localLeviEmbedding v y i = finitePlaceEmbeddingGL v (y i) := rfl
theorem dlt_jL_eq_prod_norm_det_cpow (y : LocalLevi v m) : dlt (localLeviEmbedding v y) = ∏ i, (‖(y i).val.det‖ : ℂ) ^ (rho m i : ℂ) := by
  rw [dlt, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [localLeviEmbedding_apply, Loc.adelicDet_finiteEmbedding, Loc.ideleNorm_localEmbedding, Complex.ofReal_cpow (norm_nonneg _)]; rfl
abbrev LocalTensorSpace := ⨂[ℂ] i, (locR π h v i).Y
def localBlockRepresentation (i : Fin r) : GLv (Fin (m i)) v →* Module.End ℂ (locR π h v i).Y := ((π i).loc v).π
def sg : LocalLevi v m →* Module.End ℂ (LocalTensorSpace π h v) where
  toFun y := PiTensorProduct.map fun i => localBlockRepresentation π h v i (y i)
  map_one' := by
    rw [← PiTensorProduct.map_one]; congr 1; funext i; exact map_one _
  map_mul' a b := by
    rw [← PiTensorProduct.map_mul]; congr 1; funext i; exact map_mul _ _ _
theorem sg_tprod_eq_tprod_sgi (y : LocalLevi v m) (t) : sg π h v y (PiTensorProduct.tprod ℂ t) =
    PiTensorProduct.tprod ℂ fun i => localBlockRepresentation π h v i (y i) (t i) := PiTensorProduct.map_tprod _ _
theorem smooth_localLevi_orbit (t : LocalTensorSpace π h v) : FSmooth fun y : LocalLevi v m => sg π h v y t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c t =>
    have : FSmooth fun y : LocalLevi v m => sg π h v y (PiTensorProduct.tprod ℂ t) := by
      apply SymplecticTransfer.smooth_of_eventually_rightTranslate_eq
      have : ∀ᶠ y : LocalLevi v m in nhds 1, ∀ i, localBlockRepresentation π h v i (y i) (t i) = t i := eventually_all.2 fun i => by
        have o : IsOpen {g | localBlockRepresentation π h v i g (t i) = t i} := (LocalHarmonicAnalysis.locAll.1 K _ (π i) v).1.1.1 (t i)
        exact (o.preimage (continuous_apply i : Continuous fun y : LocalLevi v m => y i)).mem_nhds (by simp)
      filter_upwards [this] with y hy
      funext x
      simp only [SymplecticTransfer.rightTranslate_apply₂, Pi.mul_apply, map_mul, Module.End.mul_apply, sg_tprod_eq_tprod_sgi, hy]
    simp only [map_smul]; exact this.smul c
  | add a b ha hb => simp only [map_add]; exact ha.add hb
def twistAux₂ {L X : Type} [Group L] [AddCommGroup X] [Module ℂ X] (d : L → ℂ) (d1 : d 1 = 1) (dm : ∀ a b, d (a * b) = d a * d b)
    (ρ : L →* Module.End ℂ X) : L →* Module.End ℂ X where
  toFun l := d l • ρ l
  map_one' := by rw [d1, map_one, one_smul]
  map_mul' a b := by rw [dm, map_mul, smul_mul_smul_comm]
theorem modulus_localLevi_one : dlt (localLeviEmbedding v (1 : LocalLevi v m)) = 1 := by rw [dlt_jL_eq_prod_norm_det_cpow]; simp
theorem modulus_localLevi_mul (a b : LocalLevi v m) : dlt (localLeviEmbedding v (a * b)) = dlt (localLeviEmbedding v a) * dlt (localLeviEmbedding v b) := by
  simp only [dlt_jL_eq_prod_norm_det_cpow, ← Finset.prod_mul_distrib, Pi.mul_apply, Units.val_mul, det_mul, norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
def rtH : AdelicLevi K m →* Module.End ℂ (AdelicLeviFunction K m) where
  toFun := rtL
  map_one' := LinearMap.ext fun f => SymplecticTransfer.rightTranslate_one₃ f
  map_mul' a b := LinearMap.ext fun f => SymplecticTransfer.rightTranslate_mul₂ a b f
def rhoP : par h (AdelicSymplecticBasics.Fv K v) →* Module.End ℂ (LocalTensorSpace π h v) :=
  (twistAux₂ (fun y => dlt (localLeviEmbedding v y)) (modulus_localLevi_one v) (modulus_localLevi_mul v) (sg π h v)).comp (lev h)
def parabolicActionLeviFunctions : par h (AdelicSymplecticBasics.Fv K v) →* Module.End ℂ (AdelicLeviFunction K m) :=
  (twistAux₂ (fun y => dlt (localLeviEmbedding v y)) (modulus_localLevi_one v) (modulus_localLevi_mul v) (rtH.comp (localLeviEmbedding v))).comp (lev h)
theorem parabolicActionLocalTensor_apply (p) (t) : rhoP π h v p t = dlt (localLeviEmbedding v (lev h p)) • sg π h v (lev h p) t := rfl
theorem parabolicActionLeviFunctions_apply (p) (u) : parabolicActionLeviFunctions h v p u = dlt (localLeviEmbedding v (lev h p)) • rt (localLeviEmbedding v (lev h p)) u := rfl
theorem mem_localInduced_iff_smooth_and_equivariant {F} : F ∈ localInducedModule π h v ↔ FSmooth F ∧ Eqv (rhoP π h v) F := by
  rw [AutomorphicComparison.mem_parabolicInducedSpace]
  have key : ∀ (l : ∀ i, GLv ((blks h).B i) v) t, (∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ ((0 : Fin r → ℂ) i + (blks h).rho i)) •
      (PiTensorProduct.map fun i => (locR π h v i).π (l i)) t =
      dlt (localLeviEmbedding v fun i => rx h i (l i)) • sg π h v (fun i => rx h i (l i)) t := fun l t => by
    rw [dlt_jL_eq_prod_norm_det_cpow]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [det_reindexBlock, rho_eq, Pi.zero_apply, zero_add]
  refine and_congr_right fun _ => ⟨fun c p g => (c _ _ g p.2.choose_spec).trans (key _ _), fun c l p g e => ?_⟩
  have := c ⟨p, l, e⟩ g
  rw [parabolicActionLocalTensor_apply, levi_uniq (lev_spec h _) ((inParabolic_iff_levi h _ _).1 e)] at this
  exact this.trans (key _ _).symm
def Tms : Set (LocalTensorSpace π h v →ₗ[ℂ] AdelicLeviFunction K m) :=
  {T | (∀ t, T t ∈ finiteVectorTensor π) ∧ ∀ y t, T (sg π h v y t) = rt (localLeviEmbedding v y) (T t)}
def LocalIntertwiners (i : Fin r) : Set ((locR π h v i).Y →ₗ[ℂ] Fa K (m i)) :=
  {j | (∀ y, j y ∈ (π i).fin) ∧ ∀ g y, j (localBlockRepresentation π h v i g y) = rt (finitePlaceEmbeddingGL v g) (j y)}
theorem fin_span (i : Fin r) : (π i).fin ⊆ Submodule.span ℂ {φ | ∃ j ∈ LocalIntertwiners π h v i, ∃ y, φ = j y} := by
  obtain ⟨ρ, hg, ha, hs⟩ := (LocalHarmonicAnalysis.flathAll K _ (π i)).fin v
  refine hs.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨j, j1, j2, y, rfl⟩
  by_cases j0 : j = 0
  · simp [j0]
  obtain ⟨e, he⟩ := (LocalHarmonicAnalysis.locAll.1 K _ (π i) v).2.2.1 ρ ⟨hg, j, j0, fun y => (j1 y).1, j2⟩
  refine Submodule.subset_span ⟨j ∘ₗ e.symm.toLinearMap, ⟨fun y => j1 _, fun g y => ?_⟩, e y, ?_⟩
  · have : ∀ y, e.symm (((π i).loc v).π g y) = ρ.π g (e.symm y) := fun y => by
      rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
    exact (congrArg j (this y)).trans (j2 _ _)
  · exact congrArg j (e.symm_apply_apply y).symm
def prM : MultilinearMap ℂ (fun i => Fa K (m i)) (AdelicLeviFunction K m) :=
  MultilinearMap.pi fun l => (MultilinearMap.mkPiAlgebra ℂ (Fin r) ℂ).compLinearMap fun i => LinearMap.proj (l i)
theorem productFunction_apply (φ : ∀ i, Fa K (m i)) : prM φ = fun l => ∏ i, φ i (l i) := by
  funext l; simp [prM]
theorem finiteVectorTensor_le_span_images : finiteVectorTensor π ≤ Submodule.span ℂ {z | ∃ T ∈ Tms π h v, ∃ t, z = T t} := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨φ, hφ, rfl⟩
  rw [← productFunction_apply]
  choose s c z e using fun i => Submodule.mem_span_set'.1 (fin_span π h v i (hφ i))
  choose j hj y hy using fun i b => (z i b).2
  rw [← funext e, MultilinearMap.map_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [MultilinearMap.map_smul_univ]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨PiTensorProduct.lift (prM.compLinearMap fun i => j i (b i)),
    ⟨fun t => ?_, fun l t => ?_⟩, PiTensorProduct.tprod ℂ fun i => y i (b i), by simp [hy]⟩)
  · induction t using PiTensorProduct.induction_on with
    | smul_tprod c t =>
      rw [map_smul, PiTensorProduct.lift.tprod]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun i => (hj i (b i)).1 (t i), productFunction_apply _⟩)
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  · induction t using PiTensorProduct.induction_on with
    | smul_tprod c t =>
      rw [map_smul, map_smul, map_smul, SymplecticTransfer.rightTranslate_smul, sg_tprod_eq_tprod_sgi, PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
      congr 1
      funext x
      simp only [MultilinearMap.compLinearMap_apply, productFunction_apply, (hj _ _).2, SymplecticTransfer.rightTranslate_apply₂, Pi.mul_apply, localLeviEmbedding_apply]
    | add a b ha hb => rw [map_add, map_add, map_add, SymplecticTransfer.rightTranslate_add, ha, hb]
end InducedModule.Fsp
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Fsp
open SymplecticTransfer (rt FSmooth rtL)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin')
open RamanujanSelberg (GK Pl)
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
  {h : ∀ i, 0 < m i} {v : Pl K}
abbrev PlF (v : Pl K) : Prop := PlaceInclusionData (fun _ => finitePlaceEmbeddingGL v) (fun _ => finitePlaceProjection v) fun n => SymplecticTransfer.IntegralGLSubgroup v (Fin n)
abbrev KeF (π : ∀ i, Cusp K (Fin (m i))) (v : Pl K) (Q : GK K (∑ i, m i) → AdelicLeviFunction K m →ₗ[ℂ] AdelicLeviFunction K m) : Prop :=
  Kern π (fun _ => finitePlaceEmbeddingGL v) (fun _ => finitePlaceProjection v) Q
theorem adelicLevi_local_parabolic (hP : PlF v) (p : par h (AdelicSymplecticBasics.Fv K v)) : HasAdelicLeviComponent (finitePlaceEmbeddingGL v p.1) (localLeviEmbedding v (lev h p)) :=
  hP.levJ _ _ _ _ (lev_spec h p)
theorem slc_rt_jF_mul_eq_tauP (hG : Grp) (hP : PlF v) (hI : InducedModuleBasicProperties) {f} (hf : f ∈ globalInducedModule π) (p : par h (AdelicSymplecticBasics.Fv K v)) (g) :
    slc (rt (finitePlaceEmbeddingGL v p.1 * g) f) = parabolicActionLeviFunctions h v p (slc (rt g f)) := by
  obtain ⟨-, g2, g3, -, -, -, g7, -⟩ := hG K r m
  funext x
  have e := (hI K r m h π).2.2.1 f hf _ _ (g7 _ _ _ _ (g2 x) (adelicLevi_local_parabolic hP p)) g
  show (dlt x)⁻¹ * f (adelicBlockDiagonal₂ x * (finitePlaceEmbeddingGL v p.1 * g)) =
    dlt (localLeviEmbedding v (lev h p)) * ((dlt (x * localLeviEmbedding v (lev h p)))⁻¹ * f (adelicBlockDiagonal₂ (x * localLeviEmbedding v (lev h p)) * g))
  rw [← mul_assoc, e, (g3 _ _).2.1]
  have := (g3 (localLeviEmbedding v (lev h p)) 1).2.2
  have := (g3 x 1).2.2
  field_simp
theorem away (hP : PlF v) {n : ℕ} (k : GK K n) : finitePlaceProjection v (k * (finitePlaceEmbeddingGL v (finitePlaceProjection v k))⁻¹) = 1 := by
  rw [map_mul, map_inv, hP.sec, mul_inv_cancel]
variable {Q : GK K (∑ i, m i) → AdelicLeviFunction K m →ₗ[ℂ] AdelicLeviFunction K m}
theorem Q_right (hQ : KeF π v Q) (k a) : Q (k * finitePlaceEmbeddingGL v a) = Q k := by
  obtain ⟨s, c, B, a1, a2⟩ := hQ.rep
  rw [a2, a2]
  exact Finset.sum_congr rfl fun b _ => by rw [(a1 b).2.1]
theorem Q_left (hP : PlF v) (hQ : KeF π v Q) (k a) : Q (finitePlaceEmbeddingGL v a * k) = Q k := by
  have e : k = k * (finitePlaceEmbeddingGL v (finitePlaceProjection v k))⁻¹ * finitePlaceEmbeddingGL v (finitePlaceProjection v k) := by simp
  rw [e, ← mul_assoc, hP.commuteOfEqOne₂ _ a _ (away hP k), Q_right hQ, Q_right hQ, Q_right hQ]
theorem translate_localLevi_mem_finiteVectorTensor (h : ∀ i, 0 < m i) (hI : InducedModuleBasicProperties) (y : LocalLevi v m) {u} (hu : u ∈ finiteVectorTensor π) : rt (localLeviEmbedding v y) u ∈ finiteVectorTensor π :=
  ((hI K r m h π).2.2.2.2.2 u hu).2.2 _ fun i => Or.inr rfl
theorem operator_comm_translate_localLevi (h : ∀ i, 0 < m i) (hP : PlF v) (hI : InducedModuleBasicProperties) (hQ : KeF π v Q) (k) (y : LocalLevi v m) {u} (hu : u ∈ finiteVectorTensor π) :
    Q k (rt (localLeviEmbedding v y) u) = rt (localLeviEmbedding v y) (Q k u) := by
  obtain ⟨s, c, B, a1, a2⟩ := hQ.rep
  rw [a2, LinearMap.sum_apply, LinearMap.sum_apply, SymplecticTransfer.rightTranslate_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, SymplecticTransfer.rightTranslate_smul]
  congr 1
  refine (a1 b).2.2.2 (rtL (localLeviEmbedding v y)) (fun w hw => ⟨translate_localLevi_mem_finiteVectorTensor h hI y hw, fun z hz => ?_⟩) u hu
  rw [SymplecticTransfer.rightTranslateLinear_apply, SymplecticTransfer.rightTranslateLinear_apply, SymplecticTransfer.rightTranslate_rightTranslate, SymplecticTransfer.rightTranslate_rightTranslate]
  congr 1
  exact funext fun i => hP.commuteOfEqOne₂ _ _ _ (hz i).2
theorem T_rho {T} (hT : T ∈ Tms π h v) (p) (t) : T (rhoP π h v p t) = parabolicActionLeviFunctions h v p (T t) := by
  rw [parabolicActionLocalTensor_apply, parabolicActionLeviFunctions_apply, map_smul, hT.2]
theorem Q_tau (hP : PlF v) (hI : InducedModuleBasicProperties) (hQ : KeF π v Q) (k) (p) {u} (hu : u ∈ finiteVectorTensor π) :
    Q k (parabolicActionLeviFunctions h v p u) = parabolicActionLeviFunctions h v p (Q k u) := by
  rw [parabolicActionLeviFunctions_apply, parabolicActionLeviFunctions_apply, map_smul, operator_comm_translate_localLevi h hP hI hQ k _ hu]
theorem lev_K (hG : Grp) (hP : PlF v) (p : par h (AdelicSymplecticBasics.Fv K v)) (hp : p.1 ∈ SymplecticTransfer.IntegralGLSubgroup v _) :
    (∀ i, lev h p i ∈ SymplecticTransfer.IntegralGLSubgroup v _) ∧ dlt (localLeviEmbedding v (lev h p)) = 1 := by
  obtain ⟨a, b⟩ := ((hG K r m).2.2.2.2.2.2.2.1 _ _ (adelicLevi_local_parabolic hP p)).2.2 (hP.kJ _ _ hp)
  refine ⟨fun i => ?_, b⟩
  have := hP.kR _ _ (a i)
  rwa [localLeviEmbedding_apply, hP.sec] at this
theorem iwasawa_decomposition_parabolic₂ (hG : Grp) (hP : PlF v) (h : ∀ i, 0 < m i) (g : GLv (Fin (∑ i, m i)) v) :
    ∃ p : par h (AdelicSymplecticBasics.Fv K v), ∃ c ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (∑ i, m i)), g = p.1 * c := by
  obtain ⟨p, y, k, hk, a, e⟩ := (hG K r m).2.2.2.2.2.2.2.2.2.1 (finitePlaceEmbeddingGL v g)
  refine ⟨⟨finitePlaceProjection v p, exists_inParabolic_of_levi h (hP.levR _ _ _ _ a)⟩, finitePlaceProjection v k, hP.kR _ _ hk, ?_⟩
  rw [← map_mul, ← e, hP.sec]
theorem exSec (hG : Grp) (hF : SmoothKFiniteClosure₂) (hP : PlF v) (hI : InducedModuleBasicProperties) (hX : InducedSectionExtension) (hQ : KeF π v Q) {T} (hT : T ∈ Tms π h v)
    {F} (hm : F ∈ localInducedModule π h v) : ∃ f ∈ globalInducedModule π, ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k f) = Q k (T (F (finitePlaceProjection v k))) := by
  obtain ⟨f1, f2⟩ := (mem_localInduced_iff_smooth_and_equivariant π h v).1 hm
  obtain ⟨s, c, B, a1, a2⟩ := hQ.rep
  obtain ⟨s', l, y, e⟩ := coords (finOn f1 (SymplecticTransfer.integralGLSubgroup_compact (v := v)))
  let c' : Fin (s * s') → Fa K (∑ i, m i) := fun a =>
    c (finProdFinEquiv.symm a).1 * fun g => l (finProdFinEquiv.symm a).2 (F (finitePlaceProjection v g))
  let u' : Fin (s * s') → AdelicLeviFunction K m := fun a => B (finProdFinEquiv.symm a).1 (T (y (finProdFinEquiv.symm a).2))
  have key : ∀ k ∈ StandardMaximalCompactAdelic K _, ∑ a, c' a k • u' a = Q k (T (F (finitePlaceProjection v k))) := fun k hk => by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, a2, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_rhs => rw [e _ ⟨_, hP.kR _ _ hk, rfl⟩]
    simp only [c', u', Equiv.symm_apply_apply, map_sum, map_smul, LinearMap.smul_apply, Pi.mul_apply, smul_smul, mul_comm]
  obtain ⟨f, hf, e'⟩ := hX K r m h π _ c' u' (fun a => ⟨((hF K _).1 _ _ (a1 _).1
      ((hF K _).2.2.2.2 v _ (f1.comp (l (finProdFinEquiv.symm a).2)))).2, (a1 _).2.2.1 _ (hT.1 _)⟩) (by
    intro κ hκ z hz k hk
    rw [key _ (Subgroup.mul_mem _ hκ hk), key _ hk]
    obtain ⟨-, -, -, -, -, -, g7, g8, -⟩ := hG K r m
    let p : par h (AdelicSymplecticBasics.Fv K v) := ⟨finitePlaceProjection v κ, exists_inParabolic_of_levi h (hP.levR _ _ _ _ hz)⟩
    have hp : p.1 ∈ SymplecticTransfer.IntegralGLSubgroup v _ := hP.kR _ _ hκ
    have hJ := hP.kJ _ _ hp
    have e1 : κ * k = κ * (finitePlaceEmbeddingGL v p.1)⁻¹ * (finitePlaceEmbeddingGL v p.1 * k) := by simp [mul_assoc]
    have e2 : F (finitePlaceProjection v (κ * k)) = rhoP π h v p (F (finitePlaceProjection v k)) := by rw [map_mul]; exact f2 p _
    rw [e2, T_rho hT, e1, hQ.eqv _ (Subgroup.mul_mem _ hκ (Subgroup.inv_mem _ hJ)) _
      (g7 _ _ _ _ hz (g8 _ _ (adelicLevi_local_parabolic hP p)).1) (away hP κ) _ (Subgroup.mul_mem _ hJ hk) _
      (by rw [← T_rho hT]; exact hT.1 _), Q_left hP hQ, Q_tau hP hI hQ _ _ (hT.1 _), parabolicActionLeviFunctions_apply, (lev_K hG hP p hp).2,
      one_smul, SymplecticTransfer.rightTranslate_rightTranslate, inv_mul_cancel_right])
  exact ⟨f, hf, fun k hk => (e' k hk).trans (key k hk)⟩
theorem uniq (h : ∀ i, 0 < m i) (hI : InducedModuleBasicProperties) {f f'} (hf : f ∈ globalInducedModule π) (hf' : f' ∈ globalInducedModule π)
    (e : ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k f) = slc (rt k f')) : f = f' :=
  sub_eq_zero.1 ((hI K r m h π).2.2.2.1 _ (Submodule.sub_mem _ hf hf') fun k hk => by
    rw [SymplecticTransfer.rightTranslate_sub, map_sub, e k hk, sub_self])
theorem slice_translate_compact_mul_local (hG : Grp) (hP : PlF v) (hI : InducedModuleBasicProperties) (hQ : KeF π v Q) {T} (hT : T ∈ Tms π h v)
    {F} (hm : F ∈ localInducedModule π h v) {f} (hf : f ∈ globalInducedModule π) (e : ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k f) = Q k (T (F (finitePlaceProjection v k))))
    (k) (hk : k ∈ StandardMaximalCompactAdelic K _) (a) : slc (rt (k * finitePlaceEmbeddingGL v a) f) = Q k (T (F (finitePlaceProjection v k * a))) := by
  obtain ⟨p, c, hc, e1⟩ := iwasawa_decomposition_parabolic₂ hG hP h (finitePlaceProjection v k * a)
  have hk' := Subgroup.mul_mem _ hk (Subgroup.inv_mem _ (hP.kJ _ _ (hP.kR _ _ hk)))
  have e2 : k * finitePlaceEmbeddingGL v a = finitePlaceEmbeddingGL v p.1 * (k * (finitePlaceEmbeddingGL v (finitePlaceProjection v k))⁻¹ * finitePlaceEmbeddingGL v c) := by
    rw [← mul_assoc, hP.commuteOfEqOne₂ _ _ _ (away hP k), mul_assoc, ← map_mul, ← e1, map_mul]; simp [mul_assoc]
  rw [e2, slc_rt_jF_mul_eq_tauP hG hP hI hf, e _ (Subgroup.mul_mem _ hk' (hP.kJ _ _ hc)), Q_right hQ, ← map_inv, Q_right hQ, e1,
    ((mem_localInduced_iff_smooth_and_equivariant π h v).1 hm).2, T_rho hT, Q_tau hP hI hQ _ _ (hT.1 _), map_inv, map_mul, away hP, one_mul, hP.sec]
theorem exMap (hG : Grp) (hF : SmoothKFiniteClosure₂) (hP : PlF v) (hI : InducedModuleBasicProperties) (hX : InducedSectionExtension) (hQ : KeF π v Q) {T} (hT : T ∈ Tms π h v) :
    ∃ α, IsFinitePlaceInducedMap π h v α ∧ ∀ F ∈ localInducedModule π h v, ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k (α F)) = Q k (T (F (finitePlaceProjection v k))) := by
  choose a a1 a2 using fun F : localInducedModule π h v => exSec hG hF hP hI hX hQ hT F.2
  let a' : localInducedModule π h v →ₗ[ℂ] Fa K (∑ i, m i) :=
    { toFun := a
      map_add' := fun F F' => uniq h hI (a1 _) (Submodule.add_mem _ (a1 _) (a1 _)) fun k hk => by
        rw [SymplecticTransfer.rightTranslate_add, map_add, a2 _ k hk, a2 _ k hk, a2 _ k hk, ← map_add, ← map_add]; rfl
      map_smul' := fun c F => uniq h hI (a1 _) (Submodule.smul_mem _ _ (a1 _)) fun k hk => by
        rw [SymplecticTransfer.rightTranslate_smul, map_smul, a2 _ k hk, a2 _ k hk, ← map_smul, ← map_smul]; rfl }
  obtain ⟨α, hα⟩ := LinearMap.exists_extend a'
  have e : ∀ F (hm : F ∈ localInducedModule π h v), α F = a ⟨F, hm⟩ := fun F hm => LinearMap.congr_fun hα ⟨F, hm⟩
  refine ⟨α, fun F hm => ⟨e F hm ▸ a1 _, fun g => ?_⟩, fun F hm k hk => e F hm ▸ a2 _ k hk⟩
  have hm' := AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _ g F hm
  rw [e F hm, e _ hm']
  refine uniq h hI (a1 _) ((hI K r m h π).2.2.2.2.1 _ (a1 _) _) fun k hk => ?_
  rw [a2 _ k hk, SymplecticTransfer.rightTranslate_rightTranslate, slice_translate_compact_mul_local hG hP hI hQ hT hm (a1 _) (a2 _) k hk]; rfl
theorem onePiece (hG : Grp) (hF : SmoothKFiniteClosure₂) (hP : PlF v) (hI : InducedModuleBasicProperties) (hX : InducedSectionExtension) (hQ : KeF π v Q) {Ψ}
    (hΨ : Ψ ∈ lifts (rhoP π h v) (Tms π h v)) : ∃ f ∈ globalInducedModule π,
    f ∈ Submodule.span ℂ {φ | ∃ α, IsFinitePlaceInducedMap π h v α ∧ φ ∈ (localInducedModule π h v).map α} ∧
      ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k f) = Q k (Ψ (finitePlaceProjection v k)) := by
  induction hΨ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T, hT, F, f1, f2, rfl⟩ := hx
    obtain ⟨α, a1, a2⟩ := exMap hG hF hP hI hX hQ hT
    have hm := (mem_localInduced_iff_smooth_and_equivariant π h v).2 ⟨f1, f2⟩
    exact ⟨α F, (a1 F hm).1, Submodule.subset_span ⟨α, a1, F, hm, rfl⟩, a2 F hm⟩
  | zero => exact ⟨0, zero_mem _, zero_mem _, fun k _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, a, b, c⟩ := hx
    obtain ⟨f', a', b', c'⟩ := hy
    exact ⟨f + f', add_mem a a', add_mem b b', fun k hk => by
      rw [SymplecticTransfer.rightTranslate_add, map_add, c k hk, c' k hk, ← map_add]; rfl⟩
  | smul t x _ hx =>
    obtain ⟨f, a, b, c⟩ := hx
    exact ⟨t • f, Submodule.smul_mem _ _ a, Submodule.smul_mem _ _ b, fun k hk => by
      rw [SymplecticTransfer.rightTranslate_smul, map_smul, c k hk, ← map_smul]; rfl⟩
theorem psi_lift (hG : Grp) (hP : PlF v) (hI : InducedModuleBasicProperties) {φ} (hφ : φ ∈ globalInducedModule π) :
    (fun a => slc (rt (finitePlaceEmbeddingGL v a) φ)) ∈ lifts (rhoP π h v) (Tms π h v) := by
  refine lift_all _ (parabolicActionLeviFunctions h v) (SymplecticTransfer.IntegralGLSubgroup v _) SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact (iwasawa_decomposition_parabolic₂ hG hP h) (fun t => ?_) _
    (fun T hT => T_rho hT) _ (fun p g => ?_) ?_ fun x hx => finiteVectorTensor_le_span_images π h v ?_
  · refine (finOn (smooth_localLevi_orbit π h v t) (isCompact_univ_pi fun i => SymplecticTransfer.integralGLSubgroup_compact (v := v) (ι := Fin (m i)))).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨lev h p, fun i _ => (lev_K hG hP p hp).1 i, ?_⟩
    rw [parabolicActionLocalTensor_apply, (lev_K hG hP p hp).2, one_smul]
  · rw [map_mul]; exact slc_rt_jF_mul_eq_tauP hG hP hI hφ p _
  · obtain ⟨U, u1, u2⟩ := (((hI K r m h π).1 φ).1 hφ).1.lev
    refine SymplecticTransfer.smooth_iff_exists_open_subgroup.2 ⟨U.comap ((MonoidHom.snd _ _).comp (finitePlaceEmbeddingGL v)),
      u1.preimage (continuous_snd.comp (hP.cJ _)), fun j hj => funext fun g => ?_⟩
    have : rt (finitePlaceEmbeddingGL v j) φ = φ := funext fun x => u2 _ hj x
    rw [SymplecticTransfer.rightTranslate_apply₂, map_mul, SymplecticTransfer.rightTranslate_mul₂, this]
  · exact ((hI K r m h π).2.1 φ hφ _ (hP.kJ _ _ hx)).2.1
end InducedModule.Fsp
namespace InducedModule
open Fsp
theorem asFs : AsFs := by
  intro hG hF hP hI hX hA K _ _ r m h π v f hf
  obtain ⟨s, φ, Q, a, e⟩ := hA K r m h π _ _ _ _ ((hP K).2 v) f hf
  choose g g1 g2 g3 using fun b => onePiece hG hF ((hP K).2 v) hI hX (a b).2
    (psi_lift (h := h) hG ((hP K).2 v) hI (a b).1)
  have : f = ∑ b, g b := uniq h hI hf (Submodule.sum_mem _ fun b _ => g1 b) fun k hk => by
    rw [e k hk, SymplecticTransfer.rightTranslate_sum, map_sum]
    exact Finset.sum_congr rfl fun b _ => (g3 b k hk).symm
  rw [this]
  exact Submodule.sum_mem _ fun b _ => g2 b
end InducedModule
end
end
