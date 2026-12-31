import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Transfer.FiniteSetDetection

noncomputable section
namespace ProPGrothendieck.SO.D
open MulAction Subgroup Topology Multiplicative Filter PadicInt AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SO.V
open ProPGrothendieck.SO.A (sm sum_map_equivariant sm_apply_sg)
theorem tr_lift {p : ℕ} {B M N : Type} [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] [AddCommGroup M] [AddCommGroup N] {ρ : Representation ℤ B M} {τ : Representation ℤ B N} (s : IsSmoothPrimaryTorsion p ρ) (π : M →+ N) (su : Function.Surjective π) (e : ∀ g m, π (ρ g m) = τ g (π m)) {d : B → N} (z : Z1 ⊤ τ d)
    (h : ∀ c, Z2 (kr ρ π e) c → (∀ (K : Subgroup B) m, Z1 K ρ m → (∀ a ∈ K, π (m a) = d a) → ∃ u, IsCoboundaryOn K (kr ρ π e) c u) → ∃ u, IsCoboundaryOn ⊤ (kr ρ π e) c u) : ∃ y, Z1 ⊤ ρ y ∧ ∀ g, π (y g) = d g := by
  classical
  obtain ⟨ld, cd⟩ := z1_top.1 z
  obtain ⟨σ, hσ⟩ := su.hasRightInverse
  have l := ld.comp (σ · - σ 0)
  obtain ⟨c, hc, ec⟩ := exists_obstruction_twoCocycle (ρ := kr ρ π e) s π.ker.subtype Subtype.val_injective (fun _ _ => rfl) l fun g k => by simp [e, hσ _, cd]
  obtain ⟨v, hv⟩ := h c hc fun K m zm q => by
    have k : ∀ a ∈ K, π (σ (d a) - σ 0 - m a) = 0 := fun a o => by simp [hσ _, q a o]
    refine ⟨fun g => if o : π (σ (d g) - σ 0 - m g) = 0 then ⟨_, o⟩ else 0, (((l.comp_continuous continuous_subtype_val).sub zm.1).comp fun x => if o : π x = 0 then (⟨x, o⟩ : π.ker) else 0 :), fun g a j b => Subtype.ext ((ec g j).trans ?_)⟩
    simp only [dif_pos (k _ a), dif_pos (k _ b), dif_pos (k _ (mul_mem a b))]
    change _ = _ - _ + ρ g (_ - _) - (_ - _)
    simp [zm.2 g a j b]; abel
  obtain ⟨lv, cv⟩ := isCoboundaryOn_top_iff.1 hv
  refine ⟨_, z1_top.2 ⟨l.sub (lv.comp Subtype.val), fun g k => ?_⟩, fun g => by simp [hσ _, show π (v g) = 0 from (v g).2]⟩
  have : _ = (v g : M) + ρ g (v k) - v (g * k) := (ec g k).symm.trans (congrArg Subtype.val (cv g k))
  simp only [Pi.sub_apply, Function.comp, map_sub] at this ⊢
  linear_combination (norm := abel) -this
theorem tr_of (sd : SubgroupCohomologyStatement) : ProductIsTransfer := by
  intro p hp B _ _ _ _ pr S _ _ _ _ _ _ F o n ⟨s₀⟩ fx α _ β σ cα cβ ασ h2 hs
  have sh : ∀ {G : Type} [Group G] [TopologicalSpace G], IsSmoothPrimaryTorsion p (1 : Representation ℤ G (ZMod p)) := sh_one fun m => ⟨1, by simp⟩
  obtain ⟨z, hz⟩ := lo_two (S := S) (c := fun g h => .const S (toZMod (α g).toAdd * (β h).toAdd)) sh ⟨((IsLocallyConstant.iff_continuous _).2 (((continuous_toZMod₃.comp cα).comp continuous_fst).mul ((continuous_toAdd.comp cβ).comp continuous_snd))).comp (LocallyConstant.const S),
    fun g k l => LocallyConstant.ext fun _ => by simp; ring⟩ hs
  obtain ⟨lz, cz⟩ := isCoboundaryOn_top_iff.1 hz
  replace cz : ∀ g h s, z (g * h) s = z g s + z h (g⁻¹ • s) - toZMod (α g).toAdd * (β h).toAdd := fun g h s => eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 (DFunLike.congr_fun (cz g h) s) :)
  have c0 : ∀ (g : α.ker) h s, z (g * h) s = z g s + z h (g⁻¹ • s) := fun g h s => by rw [cz, show α g = 1 from g.2]; simp; rfl
  have := profinite_of_isClosed₃ (U := α.ker) (isClosed_eq cα continuous_const)
  have : FirstCountableTopology α.ker := Topology.IsInducing.subtypeVal.firstCountableTopology
  have o' : IsOpen (F.subgroupOf α.ker : Set α.ker) := o.preimage continuous_subtype_val
  have := (F.subgroupOf α.ker).fintypeQuotientOfFiniteIndex
  have := QuotientGroup.discreteTopology o'
  replace sd := sd p α.ker (pro_sub pr _) S _ o' inferInstance ⟨s₀⟩ (fun A _ a => (existsUnique_congr fun s => Subgroup.map_le_iff_le_comap).1 (fx (A.map α.ker.subtype) (.of_equiv _ (A.equivMapOfInjective _ (subtype_injective _)).toEquiv)
    (mt (map_eq_bot_iff_of_injective _ (subtype_injective _)).1 a))) h2
  obtain ⟨y, u, ly, cy, e⟩ := (sd _ 1 sh).1 (fun g => z g) (isLocallyConstant_uncurry (lz.comp_continuous continuous_subtype_val)) fun g k a b => by simp [d1, c0]
  replace cy : ∀ g k q x, y (g * k) (q, x) = y g (q, x) + y k (g⁻¹ • q, g⁻¹ • x) := fun g k q x => (sub_eq_zero.1 (congrFun (congrFun (congrFun cy g) k) (q, x))).symm
  simp only [finsum_eq_sum_of_fintype] at e
  have lu : IsLocallyConstant u := by
    convert ((lz.comp_continuous continuous_subtype_val).comp (· s₀)).sub ((isLocallyConstant_of_uncurry ly).comp fun f => ∑ q, f (q, s₀)) using 1
    exact funext fun g => eq_sub_of_add_eq (e g s₀).symm
  have cu : ∀ g k, u (g * k) = u g + u k := fun g k => by
    have := (e (g * k) s₀).symm.trans (c0 g k s₀)
    simp only [e, cy, Finset.sum_add_distrib, show ∑ q, y k (g⁻¹ • q, g⁻¹ • s₀) = _ from Equiv.sum_comp (toPerm g⁻¹) fun q => y k (q, g⁻¹ • s₀)] at this
    linear_combination this
  let k := MulAut.conjNormal (H := α.ker) σ⁻¹
  have ek : ∀ g, (k g : B) = σ⁻¹ * g * σ := fun g => by simp [k]
  have ck : Continuous k := continuous_induced_rng.2 (((continuous_const.mul continuous_subtype_val).mul continuous_const).congr fun g => (ek g).symm)
  let φ : α.ker ⧸ F.subgroupOf α.ker ≃ α.ker ⧸ F.subgroupOf α.ker := Quotient.congr k.toEquiv fun a b => QuotientGroup.leftRel_apply.trans (.trans (by
    change _ ↔ (k a)⁻¹ * k b ∈ _
    rw [← map_inv, ← map_mul, mem_subgroupOf, mem_subgroupOf, ek, n.mem_comm_iff (b := σ), mul_inv_cancel_left]) QuotientGroup.leftRel_apply.symm)
  have eφ : ∀ g q, φ (g⁻¹ • q) = (k g)⁻¹ • φ q := fun g => QuotientGroup.mk_surjective.forall.2 fun a => congrArg QuotientGroup.mk ((map_mul k _ a).trans (congrArg (· * _) (map_inv k g)))
  obtain ⟨w, zw, ew⟩ := tr_lift (B := α.ker) (τ := 1) (sh.fn (S := α.ker ⧸ F.subgroupOf α.ker)) (sm _ _) (fun m => ⟨_, sm_apply_sg 1 m⟩) (sum_map_equivariant _ 1) (d := fun g => (β g).toAdd - (u (k g) - u g))
    (z1_top.2 ⟨((IsLocallyConstant.iff_continuous _).2 ((continuous_toAdd.comp cβ).comp continuous_subtype_val)).sub ((lu.comp_continuous ck).sub lu), fun g l => by simp [cu]; ring⟩) fun c hc H => (sd _ _ (sh.fn.kr _)).2 c hc fun s => by
      have f1 : ∀ g ∈ stabilizer α.ker s, g⁻¹ • s = s := fun g a => inv_mem a
      have f2 : ∀ g ∈ stabilizer α.ker s, (k g)⁻¹ • σ⁻¹ • s = σ⁻¹ • s := fun g a => inv_smul_eq_iff.2 (by rw [Subgroup.smul_def, ek, mul_smul, mul_smul, smul_inv_smul, show g.1 • s = s from a])
      refine H _ (fun g => ⟨fun q => y (k g) (φ q, σ⁻¹ • s) - y g (q, s), .of_discrete _⟩) ⟨(((isLocallyConstant_of_uncurry ly).comp_continuous ck).comp₂ (isLocallyConstant_of_uncurry ly) fun a b => (⟨fun q => a (φ q, σ⁻¹ • s) - b (q, s), .of_discrete _⟩ : LocallyConstant _ _)).comp_continuous continuous_subtype_val,
        fun g a l _ => LocallyConstant.ext fun q => ?_⟩ fun g a => ?_
      · change _ - _ = _ - _ + (y (k l) (φ (g⁻¹ • q), _) - y l (g⁻¹ • q, s))
        rw [map_mul, cy, cy, f1 g a, f2 g a, eφ]; ring
      have := (cz σ (k g) s).symm.trans ((congrArg (z · s) (by rw [ek]; group)).trans (c0 g σ s))
      rw [f1 g a, e, e, ασ, show β (k g) = β g by simp [ek], ← φ.sum_comp, toAdd_ofAdd, map_one] at this
      refine (Finset.sum_sub_distrib (fun q => y (k g) (φ q, σ⁻¹ • s)) fun q => y g (q, s)).trans ?_
      linear_combination this
  have gw : IsCoinducedCocycle fun g => ⇑(w g) := ⟨fun q => ((z1_top.1 zw).1.comp (· q)).continuous, fun g l => DFunLike.congr_fun ((z1_top.1 zw).2 g l)⟩
  obtain ⟨δ, cδ, eδ⟩ := gw.hom (O := F.subgroupOf α.ker) (s := (1 : α.ker)) fun a m => QuotientGroup.eq.2 (by simpa using m)
  refine ⟨.mk' (fun g => ofAdd (u g)) cu, δ, lu.continuous, cδ, fun a b r => toAdd.injective ?_⟩
  rw [toAdd_mul, gw.tr eδ, finsum_eq_sum_of_fintype, show ∑ q, w a q = _ from ew a, show b = k a from Subtype.ext (r.trans (ek a).symm)]
  exact (add_sub_cancel _ _).symm
end ProPGrothendieck.SO.D
