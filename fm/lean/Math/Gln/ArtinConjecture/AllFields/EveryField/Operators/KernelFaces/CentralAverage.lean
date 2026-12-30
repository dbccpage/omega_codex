import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.VertexSupports
noncomputable section
open scoped Classical
open Matrix Function Topology
namespace ArtinAllFields.EF.Op.KernelFaces
open Ch ArtinAllFields.Cx KernelFaceDefs
open Lc (IsSch)
open Kron (IsTest IsDist)
variable {K A k Z : Type} {p j a b N n : ℕ} [Field K] [NumberField K] [CommRing A] {U : Set (LeviMatrix₄ K a b)}

theorem integ_unit (u : Aˣ) (μ : Set Z → A) (f : Z → A) : (integ μ fun y => u * f y) = u * integ μ f := by
  refine (finsum_comp_equiv u.mulLeft).symm.trans (.trans (finsum_congr fun w => ?_) ((DistribMulAction.toAddEquiv A u).map_finsum _).symm)
  simp [Set.preimage, Units.smul_def, mul_left_comm]

def sc (z : (Af K)ˣ × (Af K)ˣ) (l : LeviMatrix₄ K a b) : LeviMatrix₄ K a b := (z.1.val • l.1, z.2.val • l.2)
def scHomeo (z : (Af K)ˣ × (Af K)ˣ) : LeviMatrix₄ K a b ≃ₜ LeviMatrix₄ K a b := (Homeomorph.smul z.1).prodCongr (.smul z.2)
theorem sc_pre (z) : sc z ⁻¹' U = sc z⁻¹ '' U := (congrFun (scHomeo z).image_symm U).symm
theorem sc_dom {z l} : sc z l ∈ dom p j K a ×ˢ dom p j K b ↔ l ∈ dom p j K a ×ˢ dom p j K b := and_congr (smul_dom z.1) (smul_dom z.2)
theorem sc_test (t : IsTest (dom p j K a ×ˢ dom p j K b) U) (z) : IsTest (dom p j K a ×ˢ dom p j K b) (sc z ⁻¹' U) := by
  rw [sc_pre]; exact t.image (scHomeo z⁻¹) fun _ => (sc_dom (z := z⁻¹)).2
theorem isSchwartz_comp_centralScale {F : _ → A} (s : IsSch (dom p j K a ×ˢ dom p j K b) F) (z) : IsSch (dom p j K a ×ˢ dom p j K b) fun l => F (sc z l) :=
  (s.precomp (e := sc z) (scHomeo z).isClosedEmbedding).mono fun _ => sc_dom.1

def avg (m : Set Z → A) (ι : Z → (Af K)ˣ × (Af K)ˣ) (d : Z → A) (μ : Set (LeviMatrix₄ K a b) → A) (U : Set (LeviMatrix₄ K a b)) : A := integ m fun z => d z * μ (sc (ι z) ⁻¹' U)
def times (μ : Set (Mat K a a) → A) (ν : Set (Mat K b b) → A) (U : Set (LeviMatrix₄ K a b)) : A := integ μ fun x => ν {y | (x, y) ∈ U}

theorem nat_smul [Fact p.Prime] [Algebra ℤ_[p] A] (X : Side p K) {y} (d : y ∈ dom p j K N) (z : (Af K)ˣ) :
    natMat X (z.val • y) = dilate X z (natMat X y) ∧ dens A X (z.val • y) = eps p X.P A z ^ N * dens A X y := by
  obtain ⟨g, r⟩ := exists_rel (finite_sidePlaces X) (dom_P X d)
  have r' : Tr.Rel X.P (z.val • y) (z • g) := by rw [Tr.Rel, smul_comm, show idem X.P • y = _ from r, smul_comm]; rfl
  rw [nat_eq r', nat_eq r, dens_eq X r', dens_eq X r, ← map_pow, ← map_mul]
  refine ⟨?_, congrArg _ (Units.ext (by simp [Units.smul_def]))⟩
  change sp X.P (z⁻¹.val • g⁻¹.valᵀ) _ = sp X.P z⁻¹.val z.val • _
  rw [sp, sp, add_smul, smul_assoc, smul_assoc]
  simp only [smul_comm (idem _) (Units.val _ : Af K), idem_smul_splice, idem_sp']

variable [TopologicalSpace Z] [CompactSpace Z] {m : Set Z → A} {ι : Z → (Af K)ˣ × (Af K)ˣ} (c : Continuous ι) {d : Z → A}
include c

theorem isKer_avg (s : IsLocallyConstant d) {μ : _ → A} (h : IsDist (dom p j K a ×ˢ dom p j K b) μ) :
    IsKer .univ (dom p j K a ×ˢ dom p j K b) fun U z => d z * μ (sc (ι z) ⁻¹' U) := by
  refine ⟨fun z => IsDist.const_mul (m := fun U => μ (sc (ι z) ⁻¹' U)) (fun U W u w e => h _ _ (sc_test u _) (sc_test w _) (e.preimage _)) _, fun U t => ⟨s.mul ?_, .of_compactSpace _, Set.subset_univ _⟩⟩
  have k {ι} (c : Continuous ι) : Continuous fun x : Z × LeviMatrix₄ K a b => sc (ι x.1) x.2 := by unfold sc; fun_prop
  have o := t.isClopen.preimage (k c)
  exact (slice_smooth (((isCompact_univ.prod t.1).image (continuous_fst.prodMk (k c.inv))).of_isClosed_subset o.1
    fun x m => ⟨(x.1, _), ⟨trivial, m⟩, by simp [sc, smul_smul]⟩) o).comp μ

variable (hm : IsDist .univ m)
include hm

theorem integ_avg (s : IsLocallyConstant d) {μ ν} (h : IsDist (dom p j K a) μ) (h' : IsDist (dom p j K b) ν) {F : _ → A} (f : IsSch (dom p j K a ×ˢ dom p j K b) F) :
    integ (avg m ι d (times μ ν)) F = integ m fun z => d z * integ μ fun x => integ ν fun y => F (sc (ι z) (x, y)) := by
  have P := isKer_prod h' (dom p j K a)
  refine ((isKer_avg c s (P.bind h)).integ hm f).trans (congrArg _ (funext fun z => ?_))
  exact (Lc.integ_mul_left (P.bind h).empty (isSchwartz_comp_centralScale f (ι z)) (d z)).trans (congrArg (d z * ·) (P.integ h (isSchwartz_comp_centralScale f (ι z))))

theorem cocycle_avg [Fact p.Prime] [Field k] [Algebra k K] {χ : Kˣ →* A} {T} (ne : ¬ p ∣ j) (w : ∀ z, part (wild p K)ᶜ (ι z).1 = 1 ∧ part (wild p K)ᶜ (ι z).2 = 1) {μ}
    (h : (both (site p j k a χ T) (site p j k b χ T)).IsCocycle n μ) : (both (site p j k a χ T) (site p j k b χ T)).IsCocycle n fun s => avg m ι 1 (μ s) := by
  have I (s) := isKer_avg (p := p) (j := j) c .one (h.dist s trivial)
  have z : avg m ι 1 (0 : Set (LeviMatrix₄ K a b) → A) = 0 := funext fun _ => integ_null (by simp) hm.empty
  refine ⟨⟨by rw [h.nil, z], fun s _ => (I s).bind hm, fun s U o t d => integ_null (fun z => ?_) hm.empty, fun g hg s U o t => ?_⟩, fun s l => by rw [h.deg s l, z],
    fun s U o t => (cob_integ hm (fun s => (I s).sch U t) s).trans (integ_null (fun z => by rw [ArtinSoluble.Z.K.cob_mul, h.closed s _ o (sc_test t _), mul_zero]) hm.empty)⟩
  · rw [h.supp s _ o (sc_test t _) (Set.disjoint_left.2 fun l a b => d.notMem_of_mem_left a ⟨smul_supp ne (w z).1 b.1, smul_supp ne (w z).2 b.2⟩), mul_zero]
  obtain ⟨⟨u, hu⟩, e⟩ : IsUnit g.2.2 ∧ ∀ z l, sc z (g.2.1 l) = g.2.1 (sc z l) := by
    obtain ⟨_, ⟨γ, rfl⟩, _, ⟨δ, rfl⟩, rfl⟩ := hg
    exact ⟨((Group.isUnit _).map χ).mul ((Group.isUnit _).map χ), by simp [sc, symOf, move]⟩
  rw [avg, ← hu, ← integ_unit, hu]
  refine congrArg _ (funext fun z => ?_)
  rw [← h.sym g hg s _ o (sc_test t _)]; simp [sc_pre, Set.image_image, e]

theorem avg_nat [Fact p.Prime] [NeZero j] [Algebra ℤ_[p] A] (X : Side p K) (nil : IsNilpotent (p : A)) {μ ν : _ → A} (h : IsDist (dom p j K a) μ) (h' : IsDist (dom p j K b) ν)
    {F : _ → A} (f : IsSch (dom p j K a ×ˢ dom p j K b) F) :
    integ (avg m (fun z => (mix X.P ((ι z).1⁻¹, (ι z).1), mix X.P ((ι z).2⁻¹, (ι z).2))) (fun z => eps p X.P A ((ι z).1 ^ (a * a) * (ι z).2 ^ (b * b))⁻¹)
      (times (fun U => integ μ (toKerIntegrand A X U)) fun U => integ ν (toKerIntegrand A X U))) F =
    integ (avg m ι 1 (times μ ν)) fun l => ((dens A X l.1)⁻¹ ^ a * (dens A X l.2)⁻¹ ^ b : Aˣ) * F (l.map (natMat X) (natMat X)) := by
  have I := (isInv_dom (j := j) (N := a) X).prod (isInv_dom (j := j) (N := b) X)
  have k := (isKer_nat X nil).bind h'
  rw [integ_avg (by fun_prop) hm (by exact ((eps_smooth X.P nil).comp Units.val).comp_continuous (by fun_prop)) ((isKer_nat X nil).bind h) k f,
    integ_avg c hm .one h h' (isSch_mul (I.isSchwartz_comp f) fun l m => ((dens_smooth X nil (dom_P X m.1)).prod_nhds (dens_smooth X nil (dom_P X m.2))).mono fun z e => by rw [e.1, e.2])]
  refine congrArg _ (funext fun z => ?_)
  have two {G : _ → A} (g : IsSch (dom p j K a ×ˢ dom p j K b) G) : (integ (fun U => integ μ (toKerIntegrand A X U)) fun x => integ (fun U => integ ν (toKerIntegrand A X U)) fun y => G (x, y)) =
      integ μ fun x => ((dens A X x)⁻¹ ^ a : Aˣ) * integ ν fun y => ((dens A X y)⁻¹ ^ b : Aˣ) * G (natMat X x, natMat X y) :=
    (integ_nat X nil h ((isKer_prod k _).isSch g)).trans <| congrArg _ <| funext fun x => congrArg _ <| integ_nat X nil h' <|
      (g.precomp (e := Prod.mk (natMat X x)) (LeftInverse.isClosedEmbedding (f := Prod.snd) (fun _ => rfl) continuous_snd (by fun_prop))).mono fun _ => And.right
  rw [two (isSchwartz_comp_centralScale f _), Pi.one_apply, one_mul]
  simp only [← integ_unit]
  refine congrArg _ (funext fun x => congrArg _ (funext fun y => ?_))
  by_cases d : (x, y) ∈ dom p j K a ×ˢ dom p j K b
  · simp only [sc, Prod.map, nat_smul (A := A) X (y := x) d.1, nat_smul (A := A) X (y := y) d.2, dilate, mul_inv, ← inv_pow, map_mul, map_pow, map_inv, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  · have z := support_subset_iff'.1 f.sub
    have e := I.mem.not.2 d
    rw [Prod.map_apply] at e
    simp only [fun u => z _ (I.mem.not.2 ((sc_dom (z := u)).not.2 d)), fun u => z _ ((sc_dom (z := u)).not.2 e), mul_zero]

end ArtinAllFields.EF.Op.KernelFaces
