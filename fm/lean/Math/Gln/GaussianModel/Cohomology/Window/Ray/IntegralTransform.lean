import Gln.GaussianModel.Cohomology.Window.Ray.Defs
import Gln.GaussianModel.Cohomology.Window.DirectImage
import Gln.GaussianModel.Cohomology.Window.Ordinary
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ExternalProduct

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function TensorProduct CategoryTheory
variable {k : Type} [Field k] {X Y : Variety k} {Λ B B' : Type} [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] [Ring B'] [Algebra k B']

theorem good_pull_fst {M : X.Mod} {g : (X.prod Y).G} (a : M.Good g.1) (b : Y.O.Good g.2) : ((X.fst Y).pull M).Good g :=
  ((M.isBox Y.O).ofIso (by apply Mod.boxStructureSheafIso)).good a b

theorem exists_pull_equiv (M : X.Mod) : ∃ μ : Y.A ⊗[k] M ≃+ (X.fst Y).pull M, ∀ b m, μ (b ⊗ₜ m) = (X.snd Y).ring b • (X.fst Y).toPull M m :=
  ⟨(TensorProduct.comm k _ _ ≪≫ₗ M.boxEquiv Y.O).toAddEquiv.trans (Mod.equiv (Mod.tensorCongr (.refl _) (X.snd Y).pullStructureSheafIso ≪≫ Mod.tensorRid _)).toAddEquiv, fun b m =>
    congrArg (fun a : (X.prod Y).A => a • (X.fst Y).toPull M m) ((X.snd Y).pullStructureSheafIso_toPull b)⟩

theorem LineBundleSumMap.exists_rows {m n : Type} [Fintype m] [Fintype n] (κ : LineBundleSumMap X m n) (N : X.Rep Λ) : ∃ G : m → N →ₗ[X.A] κ.onRep N, (∀ i x j, (G i x).1 j = κ.mat i j • x) ∧
    (∀ r i x, G i (N.act r x) = (κ.onRep N).act r (G i x)) ∧ (∀ i g, ∀ x ∈ N.deg (g + κ.ds i), G i x ∈ (κ.onRep N).deg g) ∧
      ∀ g, ∀ z ∈ (κ.onRep N).deg g, ∃ v : m → N, (∀ i, v i ∈ N.deg (g + κ.ds i)) ∧ ∑ i, G i (v i) = z := by
  classical
  obtain ⟨G, val⟩ : ∃ G : m → N →ₗ[X.A] κ.onRep N, ∀ i x j, (G i x).1 j = κ.mat i j • x := ⟨fun i => (κ.repHom N).hom.rangeRestrict ∘ₗ .single _ (fun _ => N) i,
    fun i x j => (rows_apply (M := N) κ.mat (Pi.single i x) j).trans (by simp [Pi.single_apply])⟩
  refine ⟨G, val, fun r i x => Subtype.ext (funext fun j => (val ..).trans ((map_smul (N.act r) (κ.mat i j) x).symm.trans (congrArg (N.act r) (val i x j).symm))),
    fun i g x h => Mod.mem_pi.2 fun j => (congrArg (· ∈ _) (val i x j)).mpr (N.smul_mem' (κ.mem i j) h), fun g z h => ?_⟩
  obtain ⟨v, hv, e⟩ := Mod.exists_preimage (κ.hom N.toMod) h z.2
  exact ⟨v, Mod.mem_pi.1 hv, Subtype.ext ((Submodule.coe_sum ..).trans (.trans (funext fun j => (Finset.sum_apply ..).trans
    ((Finset.sum_congr rfl fun i _ => val i (v i) j).trans (rows_apply (M := N) κ.mat v j).symm)) e))⟩

namespace Chart

def Lifts (c : Chart X B) (u : FormMatrixWithCoefficients X B) (κ : LineBundleSumMap (X.prod X) u.src u.tgt) : Prop :=
  ∃ (s : u.src → c.idx) (t : u.tgt → c.idx) (ar : ∀ i j, u.terms i j → c.Arrow (s i) (t j)), (∀ i, κ.ds i = (c.deg (s i), u.ds i)) ∧
    (∀ i j p, c.form (ar i j p) ∈ X.deg (c.deg (t j) - c.deg (s i))) ∧ (∀ i j p, u.coef i j p = c.e (s i) * c.op (ar i j p)) ∧
      ∀ i j, κ.mat i j = ∑ p, outer (c.form (ar i j p)) (u.form i j p)

variable {c : Chart X B} {c' : Chart Y B'} {u : FormMatrixWithCoefficients X B} {u' : FormMatrixWithCoefficients Y B'} {κ : LineBundleSumMap (X.prod X) u.src u.tgt} {κ' : LineBundleSumMap (Y.prod Y) u'.src u'.tgt}

theorem Lifts.prod (h : c.Lifts u κ) (h' : c'.Lifts u' κ') :
    (c.prod c').Lifts (u.prod u') ((κ.map ((X.fst Y).prodMap (X.fst Y))).tensor (κ'.map ((X.snd Y).prodMap (X.snd Y)))) := by
  obtain ⟨s, t, ar, ds, mem, coef, mat⟩ := h
  obtain ⟨s', t', ar', ds', mem', coef', mat'⟩ := h'
  refine ⟨fun i => (s i.1, s' i.2), fun j => (t j.1, t' j.2), fun _ _ p => (ar _ _ p.1, ar' _ _ p.2), fun i => ?_, fun _ _ _ => outer_mem (mem ..) (mem' ..),
    fun _ _ _ => by simp [coef, coef'], fun i j => ?_⟩
  · dsimp only; rw [ds, ds']; product_degrees
  · refine .trans ?_ (Fintype.sum_prod_type _).symm
    change ((X.fst Y).prodMap (X.fst Y)).ring (κ.mat i.1 j.1) * ((X.snd Y).prodMap (X.snd Y)).ring (κ'.mat i.2 j.2) = _
    rw [mat, mat', map_sum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    outer_forms; rfl

set_option maxHeartbeats 400000 in
theorem Lifts.slice (h : c.Lifts u κ) {M : X.Rep Λ} {V f} (r : c.Restricts M V f) : Slice (X.snd X) 0 (u.rep V) (κ.onRep (M.pull (X.fst X))) := by
  classical
  obtain ⟨s, t, ar, ds, mem, coef, mat⟩ := h
  obtain ⟨μ, hμ⟩ := exists_pull_equiv (Y := X) M.toMod
  let N := M.pull (X.fst X)
  have out (a b : X.A) (m : M) : outer a b • (X.fst X).toPull M m = (X.snd X).ring b • (X.fst X).toPull M (a • m) := by
    rw [map_smulₛₗ, smul_smul, ring_fst, ring_snd, outer_mul, one_mul, mul_one]
  choose π hπ using fun i v => (r.range i).ge ⟨v, rfl⟩
  obtain ⟨θ, inj, hθ⟩ : ∃ θ : c.idx → V →ₗ[k] M × V, (∀ i, Injective (θ i)) ∧ ∀ i m, θ i (f i m) = (m.1, 0) := by
    choose l e using fun i => ((f i).restrictScalars k).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (r.inj i))
    have e (i m) : l i (f i m) = m := congr($(e i) m)
    exact ⟨fun i => ⟨⟨fun v => ((l i v).1, v - f i (l i v)), by simp [add_sub_add_comm]⟩, by simp [smul_sub]⟩, fun i v w q => by
      simpa [Rep.Part.ext (x := l i v) (y := l i w) (congrArg Prod.fst q)] using congrArg Prod.snd q, by simp [e]⟩
  obtain ⟨G, val, act, deg, span⟩ := κ.exists_rows N
  refine u.slice V _ _ (κ.onRep N) (T := u.tgt → X.A ⊗[k] (M × V))
    (.mk' (fun m j => (LinearMap.inl k M V).lTensor X.A (μ.symm (m.1 j))) fun a b => funext fun j => (congrArg _ (map_add μ.symm (a.1 j) (b.1 j))).trans (map_add ..))
    (fun a b e => Subtype.ext (funext fun j => μ.symm.injective (Module.Flat.lTensor_preserves_injective_linearMap _ LinearMap.inl_injective (congrFun e j))))
    (.mk' (fun x j => (θ (t j)).lTensor X.A (x j)) fun _ _ => funext fun _ => map_add ..)
    (fun a b e => funext fun j => Module.Flat.lTensor_preserves_injective_linearMap _ (inj _) (congrFun e j))
    (fun i w => G i ((X.fst X).toPull M (π (s i) w).1)) (fun i a w => funext fun j => ?_) (fun x i w => ?_) (fun i w => ?_) fun y A h m hm => ?_
  · have e (p) : V.act (u.coef i j p) w = f _ ⟨_, M.smul_mem' (mem i j p) (π (s i) w).2⟩ := by rw [coef, V.act_mul, ← hπ]; exact r.act _ _ _ rfl
    have q : (X.snd X).ring a • (G i ((X.fst X).toPull M (π (s i) w).1)).1 j = μ (∑ p, (a * u.form i j p) ⊗ₜ (c.form (ar i j p) • (π (s i) w).1)) := by
      rw [val, mat, Finset.sum_smul, Finset.smul_sum, map_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [hμ, map_mul, mul_smul]; exact congrArg _ (out ..)
    refine .trans ?_ (congrArg ((LinearMap.inl k M V).lTensor X.A) (μ.symm_apply_eq.2 q)).symm
    change (θ (t j)).lTensor X.A (a • u.gen V i w j) = _
    simp only [FormMatrixWithCoefficients.gen_apply, Finset.smul_sum, smul_tmul', map_sum, LinearMap.lTensor_tmul, e, hθ]; rfl
  · rw [show π (s i) (x • w) = x • π (s i) w from r.inj _ (by rw [map_smul, hπ, hπ, map_smul])]
    exact act x i ((X.fst X).toPull M (π (s i) w).1)
  · exact deg i _ _ (N.mem_of_eq ((X.fst X).toPull_mem (π (s i) w).2) (by rw [ds]; product_degrees))
  · obtain ⟨v, hv, rfl⟩ := span _ m hm
    refine sum_mem fun i _ => ?_
    have add (x y : N) (a : G i x ∈ A) (b : G i y ∈ A) : G i (x + y) ∈ A := (G i).map_add x y ▸ add_mem a b
    have key {g l b} {m : M} (e : g + (X.fst X).deg l = (X.snd X).deg y + 0 + κ.ds i) (hb : b ∈ (X.prod X).deg g) (hm : m ∈ M.deg l) : G i (b • (X.fst X).toPull M m) ∈ A := by
      rw [eq_sub_of_add_eq e, ds] at hb
      refine outer_induction hb (fun a ha b hb => ?_) fun _ _ => by rw [add_smul]; exact add _ _
      obtain ⟨w, e⟩ := (r.range (s i)).le ⟨⟨a • m, M.smul_mem' ha hm (by product_degrees)⟩, rfl⟩
      have := h i b (X.O.mem_of_eq hb (by product_degrees)) w
      rw [r.inj _ ((hπ _ w).trans e)] at this
      rwa [out, (G i).map_smul]
    exact (X.fst X).pull_induction (M := M.toMod) (C := fun x => G i x ∈ A) (hv i) (by intros; apply key <;> assumption) add

end Chart
end GaussianCohomology.Window
