import Gln.AnabelianGeometry.ReciprocityLaw.LObject.FoxCocycles

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
open Function Layers.Cusps
open LObject.FoxCocycles (generators mem_of_generators)

@[ext] structure WreathProduct (P G S : Type) where
  left : S → P
  right : G

namespace WreathProduct
variable {P A G S : Type}

section topology
variable [TopologicalSpace P] [TopologicalSpace G]

instance instTopologicalSpace : TopologicalSpace (WreathProduct P G S) :=
  .induced (fun w => (w.left, w.right)) inferInstance

def homeomorph : WreathProduct P G S ≃ₜ (S → P) × G :=
  Equiv.toHomeomorphOfIsInducing
    ⟨fun w => (w.left, w.right), fun w => ⟨w.1, w.2⟩, fun _ => rfl, fun _ => rfl⟩ ⟨rfl⟩

instance instCompactSpace [CompactSpace P] [CompactSpace G] : CompactSpace (WreathProduct P G S) :=
  homeomorph.symm.compactSpace

instance instT2Space [T2Space P] [T2Space G] : T2Space (WreathProduct P G S) := homeomorph.symm.t2Space

instance instTotallyDisconnectedSpace [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (WreathProduct P G S) := homeomorph.symm.totallyDisconnectedSpace

theorem continuous_left (s : S) : Continuous fun w : WreathProduct P G S => w.left s :=
  (continuous_apply s).comp homeomorph.continuous.fst

theorem continuous_right : Continuous (right : WreathProduct P G S → G) := homeomorph.continuous.snd

theorem continuous_mk {T : Type} [TopologicalSpace T] {f : T → S → P} {g : T → G}
    (hf : ∀ s, Continuous (f · s)) (hg : Continuous g) : Continuous fun t => mk (f t) (g t) :=
  homeomorph.symm.continuous.comp ((continuous_pi hf).prodMk hg)

end topology

variable [Group P] [Group A] [Group G] [MulAction G S]

instance instMul : Mul (WreathProduct P G S) :=
  ⟨fun v w => ⟨fun s => v.left (w.right • s) * w.left s, v.right * w.right⟩⟩
instance instOne : One (WreathProduct P G S) := ⟨⟨1, 1⟩⟩
instance instInv : Inv (WreathProduct P G S) := ⟨fun w => ⟨fun s => (w.left (w.right⁻¹ • s))⁻¹, w.right⁻¹⟩⟩

theorem mul_def (v w : WreathProduct P G S) :
    v * w = ⟨fun s => v.left (w.right • s) * w.left s, v.right * w.right⟩ := rfl

instance instGroup : Group (WreathProduct P G S) :=
  .ofLeftAxioms (fun _ _ _ => by simp [mul_def, mul_assoc, mul_smul])
    (fun _ => WreathProduct.ext (funext fun _ => one_mul _) (one_mul _)) fun w => WreathProduct.ext
      (funext fun s => inv_mul_eq_one.2 (congrArg w.left (inv_smul_smul w.right s))) (inv_mul_cancel _)

def map (π : P →* A) : WreathProduct P G S →* WreathProduct A G S :=
  .mk' (fun w => ⟨fun s => π (w.left s), w.right⟩) fun _ _ => by simp [mul_def]

instance instIsTopologicalGroupOfDiscreteTopologyOfContinuousSMul [TopologicalSpace P] [IsTopologicalGroup P] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace S] [DiscreteTopology S] [ContinuousSMul G S] :
    IsTopologicalGroup (WreathProduct P G S) :=
  have h : Continuous fun y : WreathProduct P G S × S => y.1.left y.2 :=
    continuous_prod_of_discrete_right.2 continuous_left
  { continuous_mul := continuous_mk (fun s => (h.comp (continuous_fst.prodMk
      (continuous_right.snd'.smul continuous_const))).mul (continuous_left s).snd')
      (continuous_right.fst'.mul continuous_right.snd')
    continuous_inv := continuous_mk (fun _ => (h.comp (continuous_id.prodMk
      (continuous_right.inv.smul continuous_const))).inv) continuous_right.inv }

end WreathProduct

variable {G P A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [TotallyDisconnectedSpace P] [Group A] [TopologicalSpace A] [T2Space A] {g n : ℕ} {a b : Fin g → G}
  {c : Fin n → G} (h : IsSurfacePresentation a b c)
include h

theorem exists_hom {a' b' : Fin g → P} {c' : Fin n → P} (h' : surfaceWord a' b' c' = 1) :
    ∃ f : G →* P, Continuous f ∧ ∀ i, f (generators a b c i) = generators a' b' c' i := by
  choose t ht ta tb tc using fun N : OpenNormalSubgroup P => (h.2 _ _ _ _
    ((map_surfaceWord (QuotientGroup.mk' N.toSubgroup)).symm.trans (by rw [h', map_one]))).exists
  let H : Subgroup (G × P) :=
    ⨅ N, ((t N).comp (.fst G P)).eqLocus ((QuotientGroup.mk' _).comp (.snd G P))
  have mem {x y} : (x, y) ∈ H ↔ ∀ N, t N x = y := Subgroup.mem_iInf
  have closed : IsClosed (H : Set (G × P)) := by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun N => isClosed_eq (ht N).continuous.fst' QuotientGroup.continuous_mk.snd'
  have pairs (i) : (generators a b c i, generators a' b' c' i) ∈ H := mem.2 fun N => by
    obtain (i | i) | i := i
    exacts [congrFun (ta N) i, congrFun (tb N) i, congrFun (tc N) i]
  have total (x) : ∃ y, (x, y) ∈ H := by
    simpa using mem_of_generators h (H.map (.fst G P)) (isClosedMap_fst_of_compactSpace _ closed)
      (fun i => ⟨_, pairs i, rfl⟩) x
  choose f hf using total
  have unique {x y} (hy : (x, y) ∈ H) : f x = y := by
    by_contra ne
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := (f x)⁻¹ * y)) fun e => ne (inv_mul_eq_one.1 (Eq.symm e))
    exact hN (QuotientGroup.eq.1 ((mem.1 (hf x) N).symm.trans (mem.1 hy N))) rfl
  have graph : f.graph = H := Set.ext fun ⟨x, y⟩ => ⟨fun (e : f x = y) => e ▸ hf x, unique⟩
  exact ⟨.mk' f fun x y => unique (H.mul_mem (hf x) (hf y)),
    continuous_of_isClosed_graph (f := f) (graph ▸ closed), fun i => unique (pairs i)⟩

variable (hn : n ≠ 0) {π : P →* A} (hπ : Continuous π) (onto : Surjective π)
include hn hπ onto

theorem exists_lift {t : G →* A} (ht : Continuous t) :
    ∃ f : G →* P, Continuous f ∧ ∀ x, π (f x) = t x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  choose s hs using fun x => onto (t x)
  obtain ⟨w, hw⟩ : ∃ w, surfaceWord (s ∘ a) (s ∘ b) (s ∘ c) = w := ⟨_, rfl⟩
  have error : π w = 1 := by
    rw [← hw, ← t.map_one, ← h.1]
    simp only [map_surfaceWord, comp_def, hs]
  obtain ⟨f, hf, values⟩ := exists_hom h (a' := s ∘ a) (b' := s ∘ b)
    (c' := fun i => s (c i) * if i = .last n then w⁻¹ else 1) (by
      rw [← mul_inv_eq_one] at hw
      simpa [surfaceWord, List.ofFn_succ', -List.ofFn_succ, mul_assoc] using hw)
  refine ⟨f, hf, mem_of_generators h ((π.comp f).eqLocus t) (isClosed_eq (hπ.comp hf) ht) fun i =>
    (congrArg π (values i)).trans ?_⟩
  obtain (i | i) | i := i <;> simp [hs, apply_ite π, error]

open WreathProduct in
theorem exists_lift_of_isOpen {U : Subgroup G} (hU : IsOpen (U : Set G)) {t : U →* A}
    (ht : Continuous t) : ∃ f : U →* P, Continuous f ∧ ∀ x, π (f x) = t x := by
  classical
  have := QuotientGroup.discreteTopology hU
  obtain ⟨r, hr, one⟩ : ∃ r : G ⧸ U → G, (∀ s, (r s : G ⧸ U) = s) ∧ r (1 : G) = 1 :=
    ⟨fun s => if s = (1 : G) then 1 else s.out, fun s => by dsimp only; split_ifs <;> simp [*], by simp⟩
  have mem (x : G) (s) : (r (x • s))⁻¹ * (x * r s) ∈ U :=
    QuotientGroup.eq.1 ((hr _).trans (congrArg (x • ·) (hr s).symm))
  have fixed (u : U) : u.1 • ((1 : G) : G ⧸ U) = (1 : G) := QuotientGroup.eq.2 (by simp)
  let T : G →* WreathProduct A G (G ⧸ U) := .mk' (fun x => ⟨fun s => t ⟨_, mem x s⟩, x⟩)
    fun x y => by simp [mul_def, ← map_mul, mul_smul, mul_assoc]
  have : Continuous r := continuous_of_discreteTopology
  obtain ⟨f, hf, lifts⟩ := exists_lift h hn (π := map π) (t := T)
    (continuous_mk (fun s => hπ.comp (continuous_left s)) continuous_right)
    (fun w => ⟨⟨fun s => surjInv onto (w.left s), w.right⟩, by simp [map, surjInv_eq]⟩)
    (continuous_mk (fun s => ht.comp (by fun_prop)) continuous_id)
  have base (x) : (f x).right = x := congrArg right (lifts x)
  refine ⟨.mk' (fun u => (f u).left (1 : G)) fun u v => ?_,
    (continuous_left _).comp (hf.comp continuous_subtype_val),
    fun u => (congrArg (·.left (1 : G)) (lifts u)).trans (congrArg t (Subtype.ext ?_))⟩
  · simp only [Subgroup.coe_mul, map_mul, mul_def, base, fixed]
  · simp only [fixed, one, inv_one, one_mul, mul_one]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
