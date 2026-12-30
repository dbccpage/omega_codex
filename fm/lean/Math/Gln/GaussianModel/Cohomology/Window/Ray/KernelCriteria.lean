import Gln.GaussianModel.Cohomology.Window.Ray.ProjectiveComplexes
import Gln.GaussianModel.Cohomology.Window.Ordinary
import Gln.GaussianModel.Cohomology.Classes.LineBundles.ProductWithSpace
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LeftResolution

noncomputable section
namespace GaussianCohomology
open RamanujanBound RamanujanBound.Variety Function TensorProduct CategoryTheory Window
variable {k : Type} [Field k] {X : Variety k} {Λ B ι : Type} [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] {g h : X.G}

theorem Window.good_image {r : ℕ} (cd : CohomologyVanishesFrom X r) (hh : X.Ample h) {F : ℕ → X.Mod} (d : ∀ j, F (j + 1) ⟶ F j) (p : ∀ j, F j ⟶ F j) (pp : ∀ j x, p j (p j x) = p j x)
    (dp : ∀ j x, d j (p (j + 1) x) = d j x) (pd : ∀ j x, p j (d j x) = d j x) (dd : ∀ j x, d j (d (j + 1) x) = 0) (G : ∀ j ≤ r + 1, (F j).Good g)
    (ex : ∀ j ≤ r, ∀ n : ℕ, ∀ x ∈ (F (j + 1)).deg (g + n • h), p _ x = x → d j x = 0 → ∃ y, d (j + 1) y = x) : (Mod.image (d 0)).Good g := by
  let f (j) : Mod.image (d j) ⟶ Mod.image (p j) := Mod.lift (Mod.incl ..) _ (by rintro ⟨_, x, rfl⟩; exact ⟨_, pd j x⟩)
  let q (j) : Mod.image (p (j + 1)) ⟶ Mod.image (d j) := Mod.lift (Mod.incl .. ≫ d j) _ fun x => ⟨x.1, rfl⟩
  have L (j l) : (Mod.image (p j)).Good g := (G j l).retract (Mod.incl ..) (Mod.lift (p j) _ fun x => ⟨x, rfl⟩) (by rintro ⟨_, x, rfl⟩; exact Subtype.ext (pp j x))
  have short (j) (l : j ≤ r) : X.ShortExact (f (j + 1)).hom (q j).hom := by
    have z : ∀ x, q j (f (j + 1) x) = 0 := by rintro ⟨_, x, rfl⟩; exact Subtype.ext (dd j x)
    have null : X.Null (Mod.coker (Mod.lift (f (j + 1)) (q j).hom.ker z)) := Mod.null_of_ray (g := g) hh fun n => Mod.quot_deg_eq_bot <| by
      rintro ⟨⟨_, x, rfl⟩, o⟩ m
      obtain ⟨y, e⟩ := ex j l n _ m (pp _ x) (congrArg Subtype.val o)
      exact ⟨⟨_, y, rfl⟩, Subtype.ext (Subtype.ext e)⟩
    exact .of_on (.of_injective fun _ _ e => Subtype.ext congr(($e).1)) ((exactOn_iff_surjOn z).2 (.of_null null))
      (.of_surjective (by rintro ⟨_, x, rfl⟩; exact ⟨⟨_, x, rfl⟩, Subtype.ext (dp j x)⟩))
  have K (t) : ∀ j i, r ≤ i + t → j + t ≤ r + 1 → ((Mod.image (d j)).H (i + 1)).deg g = ⊥ := by
    induction t with
    | zero => exact fun j i l _ => eq_bot_iff.2 fun c _ => cd _ _ (by omega) c
    | succ t ih => exact fun j i a b => (short j (by omega)).bot₃ ((L _ (by omega)).higher i) (ih _ _ (by omega) (by omega))
  refine .of (fun m hm t => Subtype.ext ((G 0 (by omega)).eq_zero hm fun a ha => (t a ha).imp fun _ => congrArg Subtype.val)) (fun c hc => ?_) fun i => K r 0 i (by omega) (by omega)
  have s := short 0 (by omega)
  obtain ⟨b, hb, rfl⟩ := s.exists₃ hc ((Submodule.eq_bot_iff _).1 (K r 1 0 (by omega) (by omega)) _ (s.δ_mem hc))
  obtain ⟨w, -, rfl⟩ := (L 1 (by omega)).exists hb
  exact ⟨q 0 w, rfl⟩

namespace FormMatrixWithCoefficients
variable (u : FormMatrixWithCoefficients X B) (V : WindowAlgebraModule k Λ B) (β : Bases X) {e : B}

abbrev corner [Finite ι] (d : ι → X.G) (e : B) : (free V d).toMod ⟶ (free V d).toMod :=
  ⟨along X ι ((V.act e).restrictScalars k), fun h => (mem_free V).2 fun i => (Mod.copiesMap (𝟙 X.O) ((V.act e).restrictScalars k)).map_mem ((mem_free V).1 h i)⟩

theorem along_idem (h : e * e = e) (x) : along X ι ((V.act e).restrictScalars k) (along X ι ((V.act e).restrictScalars k) x) = along X ι ((V.act e).restrictScalars k) x :=
  funext fun i => by simp only [along_apply]; exact (x i).inductionOn (by simp [← V.act_mul, h]) (by simp +contextual)

theorem good_free [Finite ι] {d : ι → X.G} (h : ∀ i, X.O.Good (g + d i)) : (free V d).Good g :=
  Mod.good_pi.2 fun i => Mod.good_twist.2 (ClassSpace.Line.good_copies _ (h i))

theorem lin_eq (x j) : u.lin V x j = ∑ i, ∑ p, u.form i j p • ((V.act (u.coef i j p)).restrictScalars k).baseChange X.A (x i) := by
  rw [lin_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (x i).inductionOn (by simp [gen_apply, Finset.smul_sum, smul_tmul', mul_comm]) (by simp +contextual [Finset.sum_add_distrib])

theorem act_act (a b : B) (x) : ((V.act b).restrictScalars k).baseChange X.A (((V.act a).restrictScalars k).baseChange X.A x) =
    ((V.act (a * b)).restrictScalars k).baseChange X.A x := x.inductionOn (by simp [V.act_mul]) (by simp +contextual)

theorem lin_corner (h : ∀ i j p, e * u.coef i j p = u.coef i j p) (x) : u.lin V (along X _ ((V.act e).restrictScalars k) x) = u.lin V x :=
  funext fun j => by simp only [lin_eq, along_apply, act_act, h]

theorem corner_lin (h : ∀ i j p, u.coef i j p * e = u.coef i j p) (x) : along X _ ((V.act e).restrictScalars k) (u.lin V x) = u.lin V x :=
  funext fun j => by simp only [lin_eq, along_apply, map_sum, map_smul, act_act, h]

theorem mul_part (h : ∀ i j p, e * u.coef i j p = u.coef i j p) (i j) : e * u.part β g i j = u.part β g i j :=
  (Finset.mul_sum ..).trans (Finset.sum_congr rfl fun _ _ => by rw [mul_smul_comm, h])

theorem part_mul (h : ∀ i j p, u.coef i j p * e = u.coef i j p) (i j) : u.part β g i j * e = u.part β g i j :=
  (Finset.sum_mul ..).trans (Finset.sum_congr rfl fun _ _ => by rw [smul_mul_assoc, h])

variable {V}

def ofCoords (d : ι → X.G) (g : X.G) : ((Σ i, β.idx (g + d i)) → V) →+ ι → X.A ⊗[k] V :=
  .mk' (fun v i => β.elt _ fun t => v ⟨i, t⟩) fun _ _ => funext fun _ => map_add (β.elt _) _ _

theorem ofCoords_injective (d : ι → X.G) (g) : Injective (ofCoords (V := V) β d g) := fun _ _ e => funext fun i => congrFun (β.basis_element_injective _ (congrFun e i.1)) i.2

theorem exists_ofCoords {d : ι → X.G} {x : ι → X.A ⊗[k] V} (h : ∀ i, x i ∈ X.O.timesDeg V (g + d i)) : ∃ v, ofCoords β d g v = x := by
  choose v e using fun i => β.exists_element_eq_of_mem_timesDeg (h i)
  exact ⟨fun i => v i.1 i.2, funext e⟩

theorem along_ofCoords {d : ι → X.G} {v} (h : ∀ i, V.act e (v i) = v i) : along X ι ((V.act e).restrictScalars k) (ofCoords β d g v) = ofCoords β d g v :=
  funext fun _ => (β.baseChange_element ..).trans (congrArg _ (funext fun _ => h _))

theorem lin_ofCoords (v) : u.lin V (ofCoords β u.ds g v) = ofCoords β u.dt g (V.mat (u.part β g) v) := funext fun j => by
  refine .trans ?_ (u.element_mat_part_eq_sum β V g v j).symm
  simp [lin_apply, ofCoords, β.element_eq_sum_tmul, Fintype.sum_sigma]

end FormMatrixWithCoefficients
end GaussianCohomology
