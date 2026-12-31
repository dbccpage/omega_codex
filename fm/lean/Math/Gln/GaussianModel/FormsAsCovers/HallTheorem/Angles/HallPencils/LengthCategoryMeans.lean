import Gln.GaussianModel.Ramanujan.LengthCategory.Product
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section

namespace FormsAsCovers.Hall.Angles

open CategoryTheory Limits RamanujanBound Filter Topology Asymptotics BoundedContinuousFunction

variable {I : Type*} {l : Filter I} {w h : I → ℝ}

structure Mean (l : Filter I) (w : I → ℝ) where
  lim : (I → ℝ) →ₗ[ℝ] ℝ
  pos : 0 < lim w
  mono {h k : I → ℝ} : h =O[⊤] w → k =O[⊤] w → h ≤ᶠ[l] k → lim h ≤ lim k

theorem exists_mean (p : ∀ i, 0 < w i) {H : Set (I → ℝ)} (c : Convex ℝ H) (ne : H.Nonempty) (bdd : ∀ h ∈ H, h =O[⊤] w) (bad : ∀ h ∈ H, ¬h ≤ᶠ[l] 0) :
    ∃ Λ : Mean l w, ∀ h ∈ H, 0 ≤ Λ.lim h := by
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  let m : (I →ᵇ ℝ) →ₗ[ℝ] I → ℝ := ⟨⟨fun b i => b i * w i, fun _ _ => funext fun _ => add_mul ..⟩, fun _ _ => funext fun _ => mul_assoc ..⟩
  have onto {h} (b : h =O[⊤] w) : ∃ b, m b = h := let ⟨C, b⟩ := isBigO_top.1 b
    ⟨ofNormedAddCommGroupDiscrete (h / w) C fun i => by simpa [div_le_iff₀, (p i).ne'] using b i, funext fun i => div_mul_cancel₀ _ (p i).ne'⟩
  obtain ⟨r, inv⟩ := m.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun a b e => DFunLike.ext _ _ fun i => mul_right_cancel₀ (p i).ne' (congrFun e i))
  replace inv (b) : r (m b) = b := congr($inv b)
  have C : Convex ℝ {b : I →ᵇ ℝ | ∀ᶠ i in l, b i ≤ 0} := fun _ a _ b s t hs ht _ => (a.and b).mono fun _ h =>
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs h.1) (mul_nonpos_of_nonneg_of_nonpos ht h.2)
  obtain ⟨f, u, lo, hi⟩ := geometric_hahn_banach_open C.interior isOpen_interior (c.linear_preimage m) (Set.disjoint_left.2 fun b i j =>
    bad _ j (Eventually.mono (interior_subset i : b ∈ {b : I →ᵇ ℝ | ∀ᶠ i in l, b i ≤ 0}) fun i h => mul_nonpos_of_nonpos_of_nonneg h (p i).le))
  replace lo {b : I →ᵇ ℝ} {ε : ℝ} (pos : 0 < ε) (h : ∀ᶠ i in l, b i ≤ 0) : f b - ε * f 1 < u := by
    simpa using lo (b - ε • 1) (mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨ε, pos, fun a d => h.mono fun i h => by
      have := (le_abs_self _).trans ((dist_coe_le_dist i).trans (le_of_lt d)); simp at this; linarith⟩))
  have le {b : I →ᵇ ℝ} (h : ∀ᶠ i in l, b i ≤ 0) : f b ≤ u := le_of_forall_pos_lt_add fun η pos => by
    obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt pos (f 1); linarith [lo pos h]
  have u0 : 0 ≤ u := by simpa using le (b := 0) (by simp)
  replace le {b : I →ᵇ ℝ} (h : ∀ᶠ i in l, b i ≤ 0) : f b ≤ 0 := not_lt.1 fun pos => by
    obtain ⟨n, big⟩ := exists_lt_nsmul pos u
    exact big.not_ge (map_nsmul f n b ▸ le (h.mono fun _ h => nsmul_nonpos h n))
  refine ⟨⟨f.toLinearMap ∘ₗ r, ?_, fun a b k => ?_⟩, fun h mem => ?_⟩
  · obtain ⟨h, mem⟩ := ne
    obtain ⟨b, rfl⟩ := onto (bdd h mem)
    have h₁ := le (b := b - ‖b‖ • 1) (.of_forall fun i => by simpa using b.apply_le_norm i)
    have h₂ := lo (b := 0) one_pos (by simp)
    rw [show w = m 1 from (one_mul w).symm]; simp [inv] at h₁ h₂ ⊢; nlinarith [hi b mem, norm_nonneg b]
  · obtain ⟨x, rfl⟩ := onto a
    obtain ⟨y, rfl⟩ := onto b
    simpa [inv] using le (b := x - y) (k.mono fun i h => sub_nonpos.2 (le_of_mul_le_mul_right h (p i)))
  · obtain ⟨b, rfl⟩ := onto (bdd h mem)
    simpa [inv] using u0.trans (hi b mem)

theorem isBigO_of_between {k : I → ℝ} (b : k =O[⊤] w) (lo : ∀ i, 0 ≤ h i) (hi : ∀ i, h i ≤ k i) : h =O[⊤] w :=
  (IsBigO.of_norm_le fun i => (Real.norm_of_nonneg (lo i)).trans_le (hi i)).trans b

namespace Mean

variable (Λ : Mean l w)

theorem nonpos {k : I → ℝ} (a : h =O[⊤] w) (b : k =O[⊤] w) (small : ∀ ε > 0, ∀ᶠ i in l, h i ≤ ε * k i) : Λ.lim h ≤ 0 := le_of_forall_pos_lt_add fun η pos => by
  obtain ⟨ε, pos, lt⟩ := exists_pos_mul_lt pos (Λ.lim k)
  have := Λ.mono (k := ε • k) a (b.const_smul_left ε) (small ε pos)
  rw [map_smul, smul_eq_mul] at this; linarith

variable (C : I → Type*) [∀ i, Category (C i)] [∀ i, Abelian (C i)] [∀ i, SemiLength (C i)]

def isBdd (_ : Mean l w) : ObjectProperty (∀ i, C i) := fun X => (fun i => len (X i)) =O[⊤] w

instance : (Λ.isBdd C).IsSerreClass where
  exists_zero := ⟨_, isZero_zero _, (isBigO_zero ..).congr_left fun i => (len_of_isZero ((Pi.eval C i).map_isZero (isZero_zero _))).symm⟩
  prop_of_mono f _ h := isBigO_of_between h (by simp) fun i => (len_le_of_mono ((Pi.eval C i).map f) :)
  prop_of_epi f _ h := isBigO_of_between h (by simp) fun i => (len_le_of_epi ((Pi.eval C i).map f) :)
  prop_X₂_of_shortExact h a b := (IsBigO.add a b).congr_left fun i => (len_add _ (h.map_of_exact (Pi.eval C i))).symm

abbrev Family := (Λ.isBdd C).FullSubcategory

@[reducible] def eval (i : I) : Λ.Family C ⥤ C i where
  obj X := X.obj i
  map f := f.hom i

instance (i : I) : (Λ.eval C i).Additive := ⟨rfl⟩
instance (i : I) : PreservesFiniteLimits (Λ.eval C i) := comp_preservesFiniteLimits (Λ.isBdd C).ι (Pi.eval C i)
instance (i : I) : PreservesFiniteColimits (Λ.eval C i) := comp_preservesFiniteColimits (Λ.isBdd C).ι (Pi.eval C i)

instance : SemiLength (Λ.Family C) where
  len X := Λ.lim fun i => len (X.obj i)
  len_nonneg X := (map_zero Λ.lim).ge.trans (Λ.mono (isBigO_zero ..) X.2 (.of_forall fun _ => len_nonneg _))
  len_add _ h := (congrArg _ (funext fun i => len_add _ (h.map_of_exact (Λ.eval C i)))).trans (map_add Λ.lim _ _)

variable {Λ C} {X Y : Λ.Family C}

theorem rank_eq (f : X ⟶ Y) : rank f = Λ.lim fun i => rank (f.hom i) := congrArg Λ.lim (funext fun i => (rank_map_eq_len (Λ.eval C i) f).symm)

theorem rank_isBigO (f : X ⟶ Y) : (fun i => rank (f.hom i)) =O[⊤] w := isBigO_of_between X.2 (by simp) fun _ => rank_le_src _

theorem hom_ext {f g : X ⟶ Y} (h : ∀ i, f.hom i = g.hom i) : f = g := ObjectProperty.hom_ext _ (funext h)

variable (Λ) {D : I → Type*} [∀ i, Category (D i)] [∀ i, Abelian (D i)] [∀ i, SemiLength (D i)] (G : ∀ i, LenFunctor ℤ (C i) (D i) 1)

@[reducible] def functor : Λ.Family C ⥤ Λ.Family D where
  obj X := ⟨fun i => (G i).obj (X.obj i), IsBigO.congr_left X.2 fun i => by rw [len_obj (G i).toFunctor, one_mul]⟩
  map f := ObjectProperty.homMk fun i => (G i).map (f.hom i)
  map_id _ := hom_ext fun i => (G i).map_id _
  map_comp _ _ := hom_ext fun i => (G i).map_comp ..

instance : (Λ.functor G).Additive := ⟨hom_ext fun i => (G i).map_add⟩

instance : PreservesFiniteColimits (Λ.functor G) :=
  have _r (i) := comp_preservesFiniteColimits (Λ.eval C i) (G i).toFunctor
  have : PreservesFiniteColimits (Λ.functor G ⋙ (Λ.isBdd D).ι) := inferInstanceAs (PreservesFiniteColimits (Functor.pi' fun i => Λ.eval C i ⋙ (G i).toFunctor))
  preservesFiniteColimits_of_reflects_of_preserves _ (Λ.isBdd D).ι

variable {Λ} in
def action {R : Type*} [Ring R] (X : Λ.Family C) (ρ : ∀ i, R →+* End (X.obj i)) : R →+* End X :=
  .mk' ⟨⟨fun x => ObjectProperty.homMk fun i => ρ i x, hom_ext fun i => (ρ i).map_one⟩, fun _ _ => hom_ext fun i => (ρ i).map_mul ..⟩
    fun _ _ => hom_ext fun i => (ρ i).map_add ..

end Mean

end FormsAsCovers.Hall.Angles
