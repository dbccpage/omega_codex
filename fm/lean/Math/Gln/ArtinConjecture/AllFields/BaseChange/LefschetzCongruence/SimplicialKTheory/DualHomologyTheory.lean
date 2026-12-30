import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.SimplicialKTheory.FiniteSimplicialSets
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.HomologyTheories.Defs
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Simp
open CategoryTheory Limits Simplicial Filter

variable {T : Cohomology} {p : ℕ} [Fact p.Prime] (E : ∀ i, FinitaryExtension (dual T p i))

section
variable {A B C D A' B' C' D' : SSet.{0}} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f] (s : IsPushout f g u v)
  {f' : A' ⟶ B'} {g' : A' ⟶ C'} {u' : B' ⟶ D'} {v' : C' ⟶ D'} [Mono f'] (s' : IsPushout f' g' u' v') (i : ℤ)

variable (T p) in
theorem ev_natural (t : SubSq s) (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (d : D ⟶ D') (hf : f ≫ b = a ≫ f') (hu : u ≫ d = b ≫ u')
    (hv : v ≫ d = c ≫ v') : ∀ᶠ r in big s', ∃ k l, k ≫ r.a.1.ι = t.a.1.ι ≫ a ∧ l ≫ r.d.1.ι = t.d.1.ι ≫ d ∧
      ∀ x, (dual T p i).map k (bd T p t.po i x) = bd T p r.po i ((dual T p (i + 1)).map l x) := by
  filter_upwards [(big_a s').eventually (ev_factor (t.a.1.ι ≫ a)), (big_b s').eventually (ev_factor (t.b.1.ι ≫ b)),
    (big_c s').eventually (ev_factor (t.c.1.ι ≫ c)), (big_d s').eventually (ev_factor (t.d.1.ι ≫ d))]
    with r ⟨a', ha⟩ ⟨b', hb⟩ ⟨c', hc⟩ ⟨d', hd⟩
  refine ⟨a', d', ha, hd, bd_natural T p t.po i r.po a' b' c' d' ?_ ?_ ?_⟩
  · rw [← cancel_mono r.b.1.ι]; simp [hb, reassoc_of% ha, hf]
  · rw [← cancel_mono r.d.1.ι]; simp [hd, reassoc_of% hb, hu]
  · rw [← cancel_mono r.d.1.ι]; simp [hd, reassoc_of% hc, hv]

variable (T p) in
theorem ev_larger (t : SubSq s) : ∀ᶠ r in big s, ∃ k l, k ≫ r.a.1.ι = t.a.1.ι ∧ l ≫ r.d.1.ι = t.d.1.ι ∧
    ∀ x, (dual T p i).map k (bd T p t.po i x) = bd T p r.po i ((dual T p (i + 1)).map l x) :=
  ev_natural T p s s i t (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) rfl rfl rfl

theorem exists_conn : ∃ ψ : (E (i + 1)).L.obj D →ₗ[ℤ_[p]] (E i).L.obj A,
    ∀ (t : SubSq s) x, ψ ((E (i + 1)).of t.d.1.ι x) = (E i).of t.a.1.ι (bd T p t.po i x) := by
  refine (E (i + 1)).exists_desc (big_d s) (fun t => (E i).of t.a.1.ι ∘ₗ bd T p t.po i) fun t => ?_
  filter_upwards [ev_larger T p s i t] with r ⟨k, l, hk, hl, h⟩
  exact ⟨l, hl, fun x => by simp only [LinearMap.comp_apply, ← h, FinitaryExtension.of_map, hk]⟩

def conn : (E (i + 1)).L.obj D ⟶ (E i).L.obj A := ModuleCat.ofHom (exists_conn E s i).choose

theorem conn_of (t : SubSq s) (x) : conn E s i ((E (i + 1)).of t.d.1.ι x) = (E i).of t.a.1.ι (bd T p t.po i x) :=
  (exists_conn E s i).choose_spec t x
end

def theory : Tr.HomologyTheory p where
  H i := (E i).L
  finitary i := (E i).finitary
  torsion i X w := by
    obtain ⟨A, x, rfl⟩ := (E i).exists_of w
    obtain ⟨n, hn⟩ : ∃ n : ℕ, p ^ n • x = 0 := torsion_hom (M := T.H i (re A.1)) x
    exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩
  empty i :=
    have := subsingleton_initial T initialIsInitial i
    have : Subsingleton ((dual T p i).obj (⊥_ SSet)) := inferInstanceAs (Subsingleton (T.H i (re (⊥_ SSet)) →+ Q p))
    (E i).bijective_of.2.subsingleton
  simplex i n f := (E i).isIso_map f
    (AddEquiv.addMonoidHomCongrLeft (N := Q p) (AddEquiv.ofBijective _ (bijective_contractible T (rm f) i)).symm).bijective
  δ := conn E
  δ_natural s _ _ _ _ _ s' a b c d hf _ hu hv i := by
    refine ConcreteCategory.hom_ext _ _ fun w => ?_
    obtain ⟨t, x, rfl⟩ := ((big_d s).eventually ((E _).ev_of w)).exists
    obtain ⟨r, k, l, hk, hl, h⟩ := (ev_natural T p s s' i t a b c d hf hu hv).exists
    rw [comp_apply, comp_apply, conn_of, FinitaryExtension.map_of, FinitaryExtension.map_of, ← hk, ← hl, ← FinitaryExtension.of_map, ← FinitaryExtension.of_map, conn_of, h]
  exact₁ s i w := by
    constructor
    · obtain ⟨S, x, rfl⟩ := (E i).exists_of w
      rintro ⟨h₁, h₂⟩
      rw [FinitaryExtension.map_of] at h₁ h₂
      obtain ⟨t, ⟨k, hk⟩, h₁, h₂⟩ := (((big_a s).eventually (ev_factor S.1.ι)).and
        (((big_b s).eventually ((E i).ev_zero h₁)).and ((big_c s).eventually ((E i).ev_zero h₂)))).exists
      obtain ⟨w, hw⟩ := (bd_exact₁ T p t.po i ((dual T p i).map k x)).1
        ⟨by rw [FinFun.map_map, h₁ _ (by simp [reassoc_of% hk])], by rw [FinFun.map_map, h₂ _ (by simp [reassoc_of% hk])]⟩
      exact ⟨(E _).of t.d.1.ι w, by rw [conn_of, hw, FinitaryExtension.of_map, hk]⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨t, x, rfl⟩ := ((big_d s).eventually ((E _).ev_of w)).exists
      have := (bd_exact₁ T p t.po i _).2 ⟨x, rfl⟩
      simp only [conn_of, FinitaryExtension.map_of, ← t.hf, ← t.hg, ← FinitaryExtension.of_map, this, map_zero, and_self]
  exact₂ s i y z h := by
    obtain ⟨S, y, rfl⟩ := (E i).exists_of y
    obtain ⟨S', z, rfl⟩ := (E i).exists_of z
    rw [FinitaryExtension.map_of, FinitaryExtension.map_of] at h
    obtain ⟨t, ⟨k, hk⟩, ⟨l, hl⟩, h⟩ := (((big_b s).eventually (ev_factor S.1.ι)).and
      (((big_c s).eventually (ev_factor S'.1.ι)).and ((big_d s).eventually ((E i).ev_eq h)))).exists
    obtain ⟨x, hx⟩ := bd_exact₂ T p t.po i ((dual T p i).map k y) ((dual T p i).map l z) (by
      rw [FinFun.map_map, FinFun.map_map]; exact h _ _ (by simp [reassoc_of% hk]) (by simp [reassoc_of% hl]))
    exact ⟨(E i).of t.a.1.ι x, by rw [FinitaryExtension.map_of, ← t.hf, ← FinitaryExtension.of_map, hx.1, FinitaryExtension.of_map, hk],
      by rw [FinitaryExtension.map_of, ← t.hg, ← FinitaryExtension.of_map, hx.2, FinitaryExtension.of_map, hl]⟩
  exact₃ s i w := by
    constructor
    · obtain ⟨t, x, rfl⟩ := ((big_d s).eventually ((E _).ev_of w)).exists
      intro h
      rw [conn_of] at h
      obtain ⟨r, ⟨k, l, hk, hl, e⟩, h⟩ := ((ev_larger T p s i t).and ((big_a s).eventually ((E i).ev_zero h))).exists
      obtain ⟨y, z, h⟩ := (bd_exact₃ T p r.po i _).1 ((e x).symm.trans (h k hk))
      refine ⟨(E _).of r.b.1.ι y, (E _).of r.c.1.ι z, ?_⟩
      rw [FinitaryExtension.map_of, FinitaryExtension.map_of, ← r.hu, ← r.hv, ← FinitaryExtension.of_map, ← FinitaryExtension.of_map, ← map_add, h, FinitaryExtension.of_map, hl]
    · rintro ⟨y, z, rfl⟩
      obtain ⟨r, ⟨y, rfl⟩, z, rfl⟩ := (((big_b s).eventually ((E _).ev_of y)).and ((big_c s).eventually ((E _).ev_of z))).exists
      rw [FinitaryExtension.map_of, FinitaryExtension.map_of, ← r.hu, ← r.hv, ← FinitaryExtension.of_map, ← FinitaryExtension.of_map, ← map_add, conn_of,
        (bd_exact₃ T p r.po i _).2 ⟨y, z, rfl⟩, map_zero]

variable (T p) in
def pair (X : SSet.{0}) [X.Finite] : PadicKTheory p (SSet.toTop.obj X) ≃ₗ[ℤ_[p]] (dual T p 0).obj X →ₗ[ℤ_[p]] Q p :=
  (LinearEquiv.baseChange ℤ ℤ_[p] _ _ (T.zero (re X)).symm.toIntLinearEquiv).trans (.ofBijective (bidual p (T.H 0 (re X))) bidual_bijective)

theorem pair_pull {X Y : SSet.{0}} [X.Finite] [Y.Finite] (f : X ⟶ Y) (y x) :
    pair T p X (padicPullback p (SSet.toTop.map f).hom y) x = pair T p Y y ((dual T p 0).map f x) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul c m =>
    have (m : _) : (T.zero (re X)).symm (pull (rm f) m) = T.map 0 (rm f) ((T.zero (re Y)).symm m) := by
      rw [AddEquiv.symm_apply_eq, T.zero_natural, AddEquiv.apply_symm_apply]
    exact congrArg (fun z => c • (show T.H 0 (re X) →+ Q p from x) z) (this m)

theorem mem_padicCompletedKTheory {Z : SSet.{0}} (x) : x ∈ PadicCompletedKTheory p Z ↔
    ∀ (A A' : FinSub Z) (h : A.1 ≤ A'.1), padicPullback p (SSet.toTop.map (SSet.Subcomplex.homOfLE h)).hom (x A') = x A := by
  simp only [PadicCompletedKTheory, Submodule.mem_iInf]; rfl

def toHat (Z : SSet.{0}) : ((E 0).L.obj Z →ₗ[ℤ_[p]] Q p) →ₗ[ℤ_[p]] PadicCompletedKTheory p Z :=
  (LinearMap.pi fun A : FinSub Z => (pair T p A.1).symm.toLinearMap ∘ₗ LinearMap.lcomp ℤ_[p] (Q p) ((E 0).of A.1.ι)).codRestrict _ fun φ =>
    (mem_padicCompletedKTheory _).2 fun A A' h => (pair T p A.1).injective (LinearMap.ext fun x => by rw [pair_pull]; simp [FinitaryExtension.of_map])

theorem pair_toHat {Z : SSet.{0}} (φ) (A : FinSub Z) (x) : pair T p A.1 ((toHat E Z φ).1 A) x = φ ((E 0).of A.1.ι x) :=
  LinearMap.congr_fun ((pair T p A.1).apply_symm_apply (φ ∘ₗ (E 0).of A.1.ι)) x

theorem toHat_bijective (Z : SSet.{0}) : Function.Bijective (toHat E Z) := by
  refine ⟨fun φ ψ h => LinearMap.ext fun w => ?_, fun y => ?_⟩
  · obtain ⟨A, x, rfl⟩ := (E 0).exists_of w
    rw [← pair_toHat, h, pair_toHat]
  · obtain ⟨ψ, hψ⟩ := (E 0).exists_desc (A := fun A : FinSub Z => A) tendsto_id (fun A => pair T p A.1 (y.1 A)) fun A =>
      (eventually_ge_atTop A).mono fun B (h : A.1 ≤ B.1) => ⟨SSet.Subcomplex.homOfLE h, rfl, fun x => by
        rw [← pair_pull, (mem_padicCompletedKTheory _).1 y.2 A B h]⟩
    exact ⟨ψ, Subtype.ext (funext fun A => (pair T p A.1).injective (LinearMap.ext fun x => by rw [pair_toHat, hψ]))⟩

theorem toHat_isPull (Z' Z : SSet.{0}) (f : Z' ⟶ Z) (φ) : PadicCompletedKTheory.IsPull p f (toHat E Z' (φ ∘ₗ ((E 0).L.map f).hom)) (toHat E Z φ) :=
  fun A' A u h => (pair T p A'.1).injective (LinearMap.ext fun x => by
    rw [pair_pull, pair_toHat, pair_toHat, FinitaryExtension.of_map, h, ← FinitaryExtension.map_of]; rfl)

end ArtinAllFields.ComplexKTheory.Simp
