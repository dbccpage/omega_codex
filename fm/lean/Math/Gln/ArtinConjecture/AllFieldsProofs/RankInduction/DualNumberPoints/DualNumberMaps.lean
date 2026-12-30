import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.DeformationProblems
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PointsAsAlgebraElements
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble

section dual
variable {A K : Type} [CommRing A] [CommRing K]

def dnMap (f : A →+* K) (w : K) : DualNumber A →+* DualNumber K where
  toFun x := TrivSqZeroExt.inl (f x.fst) + TrivSqZeroExt.inr (w * f x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop]; ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp; ring

@[simp] theorem dnMap_fst (f : A →+* K) (w : K) (x : DualNumber A) : (dnMap f w x).fst = f x.fst := by simp [dnMap]

@[simp] theorem dnMap_snd (f : A →+* K) (w : K) (x : DualNumber A) : (dnMap f w x).snd = w * f x.snd := by simp [dnMap]

theorem dnMap_injective [IsDomain K] {f : A →+* K} (hf : Function.Injective f) {w : K} (hw : w ≠ 0) :
    Function.Injective (dnMap f w) := fun x y h => by
  have h1 := congrArg TrivSqZeroExt.fst h
  have h2 := congrArg TrivSqZeroExt.snd h
  rw [dnMap_fst, dnMap_fst] at h1
  rw [dnMap_snd, dnMap_snd] at h2
  exact TrivSqZeroExt.ext (hf h1) (hf (mul_left_cancel₀ hw h2))

theorem isLocalHom_inl [IsLocalRing A] : IsLocalHom (TrivSqZeroExt.inlHom A A) :=
  ⟨fun a h => by simpa using (TrivSqZeroExt.isUnit_iff_isUnit_fst (x := TrivSqZeroExt.inlHom A A a)).1 h⟩

theorem isCont_dual [IsLocalRing A] [IsLocalRing (DualNumber A)] {T : Type} [TopologicalSpace T] {f g : T → A}
    (hf : IsCont A f) (hg : IsCont A g) :
    IsCont (DualNumber A) fun t => TrivSqZeroExt.inl (f t) + TrivSqZeroExt.inr (g t) := by
  have := isLocalHom_inl (A := A)
  refine ((hf.localHom (TrivSqZeroExt.inlHom A A)).add ((hg.localHom (TrivSqZeroExt.inlHom A A)).mul
    (IsCont.const (TrivSqZeroExt.inr 1 : DualNumber A)))).congr fun t => ?_
  ext <;> simp
end dual

section sol
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {m : ℕ} {B B' : Type} [CommRing B] [CommRing B']

theorem eq_of_map_eq_of_ringHom_injective {ι : B →+* B'} (hι : Function.Injective ι) {g h : El m B} (e : g.map ι = h.map ι) : g = h := by
  rw [← Rep.of_val g, ← Rep.of_val h]
  congr 1
  funext a
  apply hι
  rw [← Rep.val_map, ← Rep.val_map, e]

theorem isSol_of_map {S : F.Lev} {Q : Sol F m B} {ι : B →+* B'} (hι : Function.Injective ι)
    (hloc : IsLoc Q.toLoc) (hcont : ∀ a, IsCont B fun g => ElementCoordinate.val (Q.x g) a)
    (one : (Q.map ι).x 1 = 1)
    (mul : ∀ g h, (Q.map ι).x (g * h) = groupLaw₂ (Q.map ι).t ((Q.map ι).x g) ((Q.map ι).x h))
    (unr : ∀ g ∈ inertiaOff F.G S.set, (Q.map ι).x g = 1)
    (chart : ∀ v : TamePrime F, ((Q.map ι).x (tau v.1)).y = 1 + orderPolyShift (Q.map ι).t ((Q.map ι).η v) ((Q.map ι).x (frob v.1)).y)
    (η_zero : ∀ v : TamePrime F, v.1 ∉ S.primes → (Q.map ι).η v = 0)
    (frame : ∀ (v : WildPrime F) (g : Dec v.1),
      groupLaw₂ (Q.map ι).t ((Q.map ι).x g) ((Q.map ι).j v) = groupLaw₂ (Q.map ι).t ((Q.map ι).j v) ((Q.map ι).c v g)) :
    IsSol S Q := by
  have hone : ∀ g, (Q.map ι).x g = 1 → Q.x g = 1 := fun g h =>
    eq_of_map_eq_of_ringHom_injective hι (h.trans (El.map_one ι).symm)
  refine ⟨hloc, ⟨hone 1 one, fun g h => eq_of_map_eq_of_ringHom_injective hι ((mul g h).trans (map_groupMul Q.t ι _ _).symm), hcont⟩,
    fun g hg => hone g (unr g hg), fun v => ?_, fun v hv => ?_,
    fun v g => eq_of_map_eq_of_ringHom_injective hι ((map_groupMul Q.t ι _ _).trans ((frame v g).trans (map_groupMul Q.t ι _ _).symm))⟩
  · apply Matrix.map_injective hι
    show (Q.x (tau v.1)).y.map ι = (1 + orderPolyShift Q.t (Q.η v) (Q.x (frob v.1)).y).map ι
    rw [Matrix.map_add _ (map_add ι), Matrix.map_one _ (map_zero ι) (map_one ι), map_orderPolyShift]
    exact chart v
  · funext i
    apply hι
    rw [Pi.zero_apply, map_zero]
    exact congrFun (η_zero v hv) i
end sol

end ArtinAllFieldsProofs.PointsAsAlgebraElements
