import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.CoordinateInverse
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.BaseChangeMap
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.PlacesAbove
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open ArtinSoluble.Z.K.Ad
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂
open scoped Classical
namespace ArtinAllFieldsLemmas.ConfigurationLocalCoordinates
variable {k K n : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [Fintype n] [DecidableEq n]

def coord (b : Module.Basis n k (SquareMatrix₂ 1 K)) (w : RamanujanSelberg.Pl K) (z : n → (w.under (𝓞 k)).adicCompletion k) : w.adicCompletion K :=
  ∑ i, ArtinAllFieldsLemmas.AdelicBaseChangeMap.loc k K w (z i) * algebraMap K _ (b i 0 0)

theorem continuous_coord (b : Module.Basis n k (SquareMatrix₂ 1 K)) (w : RamanujanSelberg.Pl K) : Continuous (coord b w) :=
  continuous_finsetSum _ fun i _ => (((ArtinAllFieldsLemmas.AdelicBaseChangeMap.continuous_loc k K w).comp (continuous_apply i)).mul continuous_const)

theorem lin_at (b : Module.Basis n k (SquareMatrix₂ 1 K)) (x : n → ArtinGalois.Z.FiniteAdeles₈ k) (w : RamanujanSelberg.Pl K) :
    lin b x 0 0 w = coord b w fun i => x i (w.under (𝓞 k)) := by
  rw [ArtinAllFieldsLemmas.FourierVariablePoint.lin_entry]
  refine (map_sum (ev w) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_mul, ArtinAllFieldsLemmas.AdelicBaseChangeMap.up_eq]
  rfl

def sph (b : Module.Basis n k (SquareMatrix₂ 1 K)) (c : (ArtinGalois.Z.FiniteAdeles₈ K)ˣ) (v : RamanujanSelberg.Pl k) : Set (n → v.adicCompletion k) :=
  {z | ∀ (w : RamanujanSelberg.Pl K) (h : w.under (𝓞 k) = v), Valued.v (c.val w * coord b w (h ▸ z)) = 1}

theorem mem_sph_iff (b : Module.Basis n k (SquareMatrix₂ 1 K)) (c : (ArtinGalois.Z.FiniteAdeles₈ K)ˣ) (v : RamanujanSelberg.Pl k) (x : n → ArtinGalois.Z.FiniteAdeles₈ k) :
    (fun i => x i v) ∈ sph b c v ↔ ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 k) = v → Valued.v (c.val w * lin b x 0 0 w) = 1 :=
  forall_congr' fun w => forall_congr' fun h => by subst h; rw [lin_at]

def single (v : RamanujanSelberg.Pl k) (z : v.adicCompletion k) : ArtinGalois.Z.FiniteAdeles₈ k :=
  ⟨Pi.single v z, (Filter.eventually_cofinite.2 ((Set.finite_singleton v).subset fun u hu => by
    by_contra h
    rw [Set.mem_singleton_iff] at h
    simp [Pi.single_eq_of_ne h] at hu))⟩

theorem single_self (v : RamanujanSelberg.Pl k) (z : v.adicCompletion k) : single v z v = z := Pi.single_eq_same v z

theorem single_ne {v u : RamanujanSelberg.Pl k} (z : v.adicCompletion k) (h : u ≠ v) : single v z u = 0 := Pi.single_eq_of_ne h _

theorem isClopen_unit (w : RamanujanSelberg.Pl K) : IsClopen {t : w.adicCompletion K | Valued.v t = 1} :=
  by simpa [IsClopen, Valuation.restrict_eq_one_iff] using
    (⟨Valued.isClosed_sphere _ (1 : _), Valued.isOpen_sphere _ one_ne_zero⟩ : IsClopen {t : w.adicCompletion K | Valued.v.restrict t = 1})

theorem isOpen_sph (b : Module.Basis n k (SquareMatrix₂ 1 K)) (c : (ArtinGalois.Z.FiniteAdeles₈ K)ˣ) (v : RamanujanSelberg.Pl k) : IsOpen (sph b c v) := by
  have e : sph b c v = ⋂ w ∈ above K ({v} : Set (RamanujanSelberg.Pl k)),
      {z | ∀ h : w.under (𝓞 k) = v, Valued.v (c.val w * coord b w (h ▸ z)) = 1} := by
    ext z; simp [sph, above]
  rw [e]
  refine (ArtinAllFieldsProofs.Z.X.headAbove_holds k K {v} (Set.finite_singleton v)).isOpen_biInter fun w hw => ?_
  obtain rfl : w.under (𝓞 k) = v := hw
  have : IsOpen {z | Valued.v (c.val w * coord b w z) = 1} :=
    (isClopen_unit w).2.preimage (continuous_const.mul (continuous_coord b w))
  simpa using this

theorem isCompact_sph (b : Module.Basis n k (SquareMatrix₂ 1 K)) (c : (ArtinGalois.Z.FiniteAdeles₈ K)ˣ) (v : RamanujanSelberg.Pl k) : IsCompact (sph b c v) := by
  obtain ⟨G, cG, Gl, lG⟩ := ArtinAllFieldsLemmas.FourierVariablePoint.exists_inv b
  let C : Set (ArtinGalois.Z.FiniteAdeles₈ K) := (integralFiniteAdeles₈ K : Set (ArtinGalois.Z.FiniteAdeles₈ K)) ∩ ⋂ w ∈ above K ({v} : Set (RamanujanSelberg.Pl k)), {u | Valued.v (u w) = 1}
  have hC : IsCompact C := isCompact_integral_finiteAdeles.inter_right (isClosed_biInter fun w _ =>
    (isClopen_unit w).1.preimage (RestrictedProduct.continuous_eval w))
  let f : ArtinGalois.Z.FiniteAdeles₈ K → n → v.adicCompletion k := fun u i => G (Matrix.of fun _ _ => c⁻¹.val * u) i v
  have cf : Continuous f := continuous_pi fun i => (RestrictedProduct.continuous_eval v).comp ((continuous_apply i).comp
    (cG.comp (continuous_matrix fun _ _ => continuous_const.mul continuous_id)))
  have e : sph b c v = f '' C := by
    refine Set.Subset.antisymm (fun z hz => ?_) ?_
    · let x : n → ArtinGalois.Z.FiniteAdeles₈ k := fun i => single v (z i)
      have xz : (fun i => x i v) = z := funext fun i => single_self v (z i)
      rw [← xz, mem_sph_iff] at hz
      refine ⟨c.val * lin b x 0 0, ⟨fun w => ?_, Set.mem_iInter₂.2 fun w hw => hz w hw⟩, ?_⟩
      · by_cases h : w.under (𝓞 k) = v
        · exact (hz w h).le
        · show Valued.v (c.val w * lin b x 0 0 w) ≤ 1
          simp [lin_at, coord, x, single_ne _ h]
      · funext i
        show G (Matrix.of fun _ _ => c⁻¹.val * (c.val * lin b x 0 0)) i v = z i
        rw [show (Matrix.of fun _ _ => c⁻¹.val * (c.val * lin b x 0 0)) = lin b x from
          Matrix.ext fun r s => by rw [Subsingleton.elim r 0, Subsingleton.elim s 0, of_apply, Units.inv_mul_cancel_left]]
        rw [Gl]; exact congrFun xz i
    · rintro _ ⟨u, ⟨-, hu⟩, rfl⟩
      show (fun i => G (Matrix.of fun _ _ => c⁻¹.val * u) i v) ∈ _
      rw [mem_sph_iff, lG]
      intro w hw
      show Valued.v ((c.val * (c⁻¹.val * u)) w) = 1
      rw [Units.mul_inv_cancel_left]
      exact Set.mem_iInter₂.1 hu w hw
  exact e ▸ hC.image cf

def sphereCompactOpen (b : Module.Basis n k (SquareMatrix₂ 1 K)) (c : (ArtinGalois.Z.FiniteAdeles₈ K)ˣ) (v : RamanujanSelberg.Pl k) :
    TopologicalSpace.CompactOpens (n → v.adicCompletion k) :=
  ⟨⟨sph b c v, isCompact_sph b c v⟩, isOpen_sph b c v⟩

theorem zero_not_mem_sph (b : Module.Basis n k (SquareMatrix₂ 1 K)) (c : (ArtinGalois.Z.FiniteAdeles₈ K)ˣ) {v : RamanujanSelberg.Pl k}
    (h : ∃ w : RamanujanSelberg.Pl K, w.under (𝓞 k) = v) : (0 : n → v.adicCompletion k) ∉ sph b c v := fun hz => by
  obtain ⟨w, rfl⟩ := h
  simpa [coord] using hz w rfl

theorem smul_sph (b : Module.Basis n k (SquareMatrix₂ 1 K)) (c : (ArtinGalois.Z.FiniteAdeles₈ K)ˣ) (v : RamanujanSelberg.Pl k) (M : Matrix n n k) (g : K)
    (hg : ∀ w : RamanujanSelberg.Pl K, w.valuation K g = 1)
    (hM : ∀ j, ∑ i, algebraMap k K (M i j) * b i 0 0 = g * b j 0 0) (z : n → v.adicCompletion k) (hz : z ∈ sph b c v) :
    M.map (algebraMap k _) *ᵥ z ∈ sph b c v := by
  intro w h
  subst h
  have e : coord b w (M.map (algebraMap k _) *ᵥ z) = algebraMap K _ g * coord b w z := by
    simp only [coord, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← map_mul (algebraMap K (w.adicCompletion K)), ← hM j, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, ArtinAllFieldsLemmas.AdelicBaseChangeMap.loc_algebraMap]
    ring
  have hz' : Valued.v (c.val w * coord b w z) = 1 := hz w rfl
  show Valued.v (c.val w * coord b w (M.map (algebraMap k _) *ᵥ z)) = 1
  rw [e, mul_left_comm, map_mul, hz', mul_one, v_alg, hg]

end ArtinAllFieldsLemmas.ConfigurationLocalCoordinates
