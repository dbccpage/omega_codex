import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.XiElement
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Star
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.TowerDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.TransferToAllCoefficients
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (B : Base p) (t : Bool) {K : Fld E} [B.Over K.G] {ι R R' : Type} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R'] (j : Blk.Unr p →+* R) {x : MatRep K.G ι R} {X S₀ S T : K.Lev}
variable {S' T' : ℕ → K.Lev} {a' b' : ∀ m, 𝔸 R (S' m).LevelClassGroup} {a b : 𝔸 (UltraRing R) S.LevelClassGroup} (hK : IsFixedField K.G)
include hK

theorem exists_stages (S : K.Lev) : ∃ S', Stages S S' := DeterminantLimit.exists_stages hK S
theorem stages_const (h : ∀ w ∈ S, w.IsFixed) : Stages S fun _ => S := DeterminantLimit.stages_const hK h

variable (st : Stages S S')
include st
theorem Stages.mod (k : Stages T T') (l : S ≤ T) : ∀ᶠ m in NatHyperfilter, Mod (S' m) (T' m) := DeterminantLimit.stages_mod hK st k l
theorem existsUnique_isLim {N} (h : ∀ᶠ m in NatHyperfilter, HasPole N (a' m)) : ∃! a : 𝔸 _ S.LevelClassGroup, IsLim a' a :=
  existsUnique_of_exists_of_unique (DeterminantLimit.exists_lim hK st h) fun _ _ a b => DeterminantLimit.lim_unique hK st a b (.of_forall fun _ => rfl)
theorem IsLim.mul (h : IsLim a' a) (k : IsLim b' b) : IsLim (a' * b') (a * b) := DeterminantLimit.lim_mul hK st h k
theorem exists_isLim_inc (u' : ∀ m, 𝕀 R (S' m).LevelClassGroup) : ∃ u, IsLim (fun m => inc R _ (u' m)) (inc _ S.LevelClassGroup u) ∧ (IsUnit u ↔ ∀ᶠ m in NatHyperfilter, IsUnit (u' m)) :=
  ⟨_, DeterminantLimit.lim_inc hK st u', DeterminantLimit.isUnit_iwasawaUltralimitHom_iff hK st u'⟩
theorem isLim_glob (hX : ∀ w ∈ X, w.IsFixed) (l : X ≤ S) (c : 𝔸 R X.H) : IsLim (fun m => glob X (S' m) c) (glob X S (measureRingMap (algebraMap R _) c)) := by
  rw [show glob _ S (measureRingMap (algebraMap R (UltraRing R)) c) = measureRingMap (algebraMap R _) (glob _ S c) from push_mapCoeff ..]; exact DeterminantLimit.lim_glob hK st hX l c

variable {x' : ℕ → MatRep K.G ι R} (hx : Small S x) (hx' : ∀ᶠ m in NatHyperfilter, Small (S' m) (x' m)) (lim : RepLim x' x)
include hx hx' lim

theorem IsLim.down_eq (h : IsLim a' a) (k : Stages T T') (l : S ≤ T) {c' : ∀ m, 𝔸 R (T' m).LevelClassGroup} {c} (hc : IsLim c' c)
    (e : ∀ᶠ m in NatHyperfilter, ∀ l : S' m ≤ T' m, down l (c' m) = euler (x' m) (S' m) (T' m) * a' m) : down l c = euler (x.base (UltraRing R)) S T * a := by
  obtain ⟨φ, hφ⟩ := (Filter.skolem (P := fun m (φ : (T' m).LevelClassGroup →ₜ* (S' m).LevelClassGroup) => ∃ l : S' m ≤ T' m, φ = Cl.map le_rfl l)).1
    ((DeterminantLimit.stages_mod hK st k l).mono fun m h => ⟨_, h.le, rfl⟩)
  refine DeterminantLimit.lim_unique hK st (DeterminantLimit.lim_push hK k hK st hc (Cl.map le_rfl l) φ (fun _ => Cl.map_cl _ _) (hφ.mono fun m ⟨_, e⟩ _ => e ▸ Cl.map_cl _ _))
    (DeterminantLimit.lim_mul hK st (DeterminantLimit.lim_euler hK st hx hx' lim k) h) ((hφ.and e).mono fun m ⟨⟨l, a⟩, b⟩ => a ▸ b l)

theorem isLim_Xi (same : ∀ᶠ m in NatHyperfilter, ∀ v : B.PrimesAboveP K.K, cpt (x' m) v = cpt x v) (h₀ : Small S₀ x) (fix : ∀ w ∈ S₀, w.IsFixed) : ∃ u, IsUnit u ∧
    IsLim (fun m => Xi B t j (x' m) (S' m)) (inc _ _ u * measureRingMap (algebraMap R _) (Xi B t j x S)) := by
  obtain ⟨b, e : b = 1, h⟩ := DeterminantLimit.lim_Xi hK st B t j hx hx' lim
    (same.mono fun m e v g => (DFunLike.congr_fun (e v) g).trans (DeterminantLimit.rep_std hK h₀.isRep fix _).symm) ⊥
    fun v n e => ⟨1, DeterminantLimit.moves_one B t j hx v (by rw [← DeterminantLimit.rep_std hK h₀.isRep fix, e, map_one]), Matrix.det_one⟩
  rwa [e, one_mul] at h

theorem IsLim.sim (h : IsLim a' a) (hX : ∀ w ∈ X, w.IsFixed) (l : X ≤ S) (c : 𝔸 R X.H) (same : ∀ᶠ m in NatHyperfilter, ∀ v : B.PrimesAboveP K.K, cpt (x' m) v = cpt x v)
    (e : ∀ᶠ m in NatHyperfilter, ∃ u, IsUnit u ∧ a' m = inc R (S' m).LevelClassGroup u * glob X (S' m) c * Xi B t j (x' m) (S' m)) (h₀ : Small S₀ x) (fix : ∀ w ∈ S₀, w.IsFixed) :
    ∃ u, IsUnit u ∧ a = inc (UltraRing R) S.LevelClassGroup u * measureRingMap (algebraMap R (UltraRing R)) (glob X S c * Xi B t j x S) := by
  obtain ⟨y, hy⟩ := Filter.skolem.1 e
  obtain ⟨u, hu, k⟩ := isLim_Xi B t j hK st hx hx' lim same h₀ fix
  refine ⟨_, ((DeterminantLimit.isUnit_iwasawaUltralimitHom_iff hK st y).2 (hy.mono fun _ h => h.1)).mul hu, ?_⟩
  rw [DeterminantLimit.lim_unique hK st h (DeterminantLimit.lim_mul hK st (DeterminantLimit.lim_mul hK st (DeterminantLimit.lim_inc hK st y) (DeterminantLimit.lim_glob hK st hX l c)) k) (hy.mono fun _ h => h.2),
    map_mul, map_mul, mul_mul_mul_comm]

theorem IsLim.star (h : IsLim a' a) (hX : ∀ w ∈ X, w.IsFixed) (k : Stages T T') (pa : IsPrimitive a) (px : IsPrimitive (Xi B t j x S))
    (H : ∀ e : ℕ, ∀ᶠ m in NatHyperfilter, ∀ U, IsKer X.set (T' m).set U → Star (maximalIdeal R ^ e) U (a' m) (Xi B t j (x' m) _))
    {U} (hU : IsKer X.set T.set U) : Star ⊥ U a (measureRingMap (algebraMap R _) (Xi B t j x S)) := by
  refine star_of_points pa ((isPrimitive_mapCoeff _).2 px) (UltraRing.mk_surjective.forall.2 fun r n => ?_)
  obtain ⟨e, n⟩ := not_forall.1 (mt UltraRing.mk_eq_zero.2 n)
  have : Nontrivial (R ⧸ maximalIdeal R ^ (e + 1)) := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.pow_le_self e.succ_ne_zero))
  have su := Ideal.Quotient.mk_surjective (I := maximalIdeal R ^ (e + 1))
  have := IsLocalRing.of_surjective' _ su
  have := IsLocalHom.of_surjective _ su
  have nil : maximalIdeal (R ⧸ maximalIdeal R ^ (e + 1)) ^ (e + 1) = ⊥ := by
    rw [← map_maximalIdeal_of_surjective _ su, ← Ideal.map_pow]; exact Ideal.map_quotient_self _
  have := (isArtinianRing_iff_isNilpotent_maximalIdeal _).2 ⟨_, nil⟩
  have : IsCNL (R ⧸ maximalIdeal R ^ (e + 1)) := {}
  refine ⟨UltraRing (R ⧸ maximalIdeal R ^ (e + 1)), inferInstance, inferInstance, UltraRing.map (Ideal.Quotient.mk _), inferInstance, fun z => n ?_,
    DeterminantLimit.star_nil hK st B t j _ hx hx' lim h hX k nil (H _) hU⟩
  exact ((UltraRing.mk_eq_zero (a := fun m => Ideal.Quotient.mk _ (r m))).1 z (e + 1)).mono fun m h =>
    Ideal.pow_le_pow_right e.le_succ (Ideal.Quotient.eq_zero_iff_mem.1 (nil.le h))

end ArtinAllFields.EF.MC
