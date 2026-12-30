import Gln.ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Defs
open CategoryTheory Limits Filter
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim
open FiniteProjectiveDimension₂
variable {R : Type} [CommRing R] {p : ℕ}

lemma per_map {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B] (φ : A →ₗ[R] B) (s : Module.End R A)
    (t : Module.End R B) (h : ∀ x, φ (s x) = t (φ x)) (a : ℕ) (x : A) : φ (per p s a x) = per p t a (φ x) := by
  have (j : ℕ) : φ ((s ^ j) x) = (t ^ j) (φ x) := by
    simp only [Module.End.pow_apply]; exact Function.Semiconj.iterate_right h j x
  unfold per
  split_ifs <;> simp [h, this]

variable {K L K' L' : ChainComplex (ModuleCat.{0} R) ℕ}

lemma sq_apply {f : K ⟶ L} {b : L ⟶ L'} {a : K ⟶ K'} {g : K' ⟶ L'} (w : f ≫ b = a ≫ g) (i x) : b.f i (f.f i x) = g.f i (a.f i x) :=
  congrArg (fun u : K ⟶ L' => u.f i x) w

lemma borel_differential_map {σ : K ⟶ K} {τ : L ⟶ L} {φ : K ⟶ L} (w : σ ≫ φ = φ ≫ τ) (n x i) :
    borel₂ p τ n (fun i => φ.f i (x i)) i = φ.f i (borel₂ p σ n x i) := by
  simp only [borel₂, map_add, map_zsmul]
  exact congrArg₂ (_ • · + ·) (ConcreteCategory.congr_hom (φ.comm _ _) _) (Lim.per_map (φ.f i).hom _ _ (sq_apply w i) _ _).symm

lemma borel_differential_map_of_lt {σ : K ⟶ K} {τ : L ⟶ L} {φ : K ⟶ L} (w : σ ≫ φ = φ ≫ τ) {N} {x : ∀ i, K.X i} {y : ∀ i, L.X i}
    (h : ∀ i ≤ N, φ.f i (x i) = y i) {n i} (hi : i < N) : φ.f i (borel₂ p σ n x i) = borel₂ p τ n y i := by
  rw [← Lim.borel_differential_map w]
  simp only [borel₂, h i hi.le, h (i + 1) hi]

structure IsCol (F : ℕ ⥤ ChainComplex (ModuleCat.{0} R) ℕ) (ι : ∀ c, F.obj c ⟶ K) : Prop where
  w {c c'} (h : c ⟶ c') (i x) : (ι c').f i ((F.map h).f i x) = (ι c).f i x
  lift (N : ℕ) (x : ∀ i, K.X i) : ∀ᶠ c in atTop, ∃ y : ∀ i, (F.obj c).X i, ∀ i ≤ N, (ι c).f i (y i) = x i
  eq (N c : ℕ) (x y : ∀ i, (F.obj c).X i) : (∀ i ≤ N, (ι c).f i (x i) = (ι c).f i (y i)) →
    ∀ᶠ c' in atTop, ∀ i ≤ N, ∀ h : c ⟶ c', (F.map h).f i (x i) = (F.map h).f i (y i)

lemma isCol {F : ℕ ⥤ ChainComplex (ModuleCat.{0} R) ℕ} {s : Cocone F} (hs : IsColimit s) : IsCol (K := s.pt) F s.ι.app := by
  have t (i : ℕ) := isColimitOfPreserves (forget _) (isColimitOfPreserves (HomologicalComplex.eval _ _ i) hs)
  have w {c c'} (h : c ⟶ c') (i x) : (s.ι.app c').f i ((F.map h).f i x) = (s.ι.app c).f i x :=
    congrArg (fun u : F.obj c ⟶ s.pt => u.f i x) (s.w h)
  refine ⟨w, fun N x => ?_, fun N c x y h => (Set.finite_Iic N).eventually_all.2 fun i hi => ?_⟩
  · have : ∀ᶠ c in atTop, ∀ i ≤ N, ∃ y, (s.ι.app c).f i y = x i := (Set.finite_Iic N).eventually_all.2 fun i _ => by
      obtain ⟨c, y, e⟩ := Types.jointly_surjective_of_isColimit (t i) (x i)
      exact eventually_atTop.2 ⟨c, fun c' h => ⟨_, (w (homOfLE h) i y).trans e⟩⟩
    refine this.mono fun c h => ?_
    choose! y hy using h
    exact ⟨y, hy⟩
  · obtain ⟨b, f, e⟩ := (Types.FilteredColimit.isColimit_eq_iff' (t i) (i := c) (x i) (y i)).1 (h i hi)
    refine eventually_atTop.2 ⟨b, fun c' l g => ?_⟩
    rw [show g = f ≫ homOfLE l from rfl, F.map_comp]
    exact congrArg ((F.map (homOfLE l)).f i) e

variable {σ : K ⟶ K} {τ : L ⟶ L} {f : K ⟶ L} {n m : ℕ}

theorem borel_colim {F G : ℕ ⥤ ChainComplex (ModuleCat.{0} R) ℕ} {a : ∀ c, F.obj c ⟶ K} {b : ∀ c, G.obj c ⟶ L} (ha : IsCol F a)
    (hb : IsCol G b) (s : F ⟶ F) (t : G ⟶ G) (g : F ⟶ G) (hs : ∀ c, s.app c ≫ a c = a c ≫ σ) (ht : ∀ c, t.app c ≫ b c = b c ≫ τ)
    (hg : ∀ c, g.app c ≫ b c = a c ≫ f) (h : ∀ c, BorelHomologyInjective p (s.app c) (t.app c) n (g.app c) ∧ BorelHomologySurjective p (s.app c) (t.app c) m (g.app c)) :
    BorelHomologyInjective p σ τ n f ∧ BorelHomologySurjective p σ τ m f := by
  refine ⟨fun x y hx hy => ?_, fun y hy => ?_⟩
  · obtain ⟨c, ⟨x', ex⟩, y', ey⟩ := ((ha.lift (n + 2) x).and (hb.lift (n + 2) y)).exists
    have A := ha.eq n c (borel₂ p (s.app c) n x') (fun _ => 0) fun i hi => by rw [borel_differential_map_of_lt (hs c) ex (by omega), hx i hi, map_zero]
    have B := hb.eq (n + 1) c (borel₂ p (t.app c) (n + 1) y') (fun i => (g.app c).f i (x' i)) fun i hi => by
      rw [borel_differential_map_of_lt (ht c) ey (by omega), hy i hi, sq_apply (hg c), ex i (by omega)]
    obtain ⟨c', l, A, B⟩ := ((eventually_ge_atTop c).and (A.and B)).exists
    have u := homOfLE l
    obtain ⟨w, hw⟩ := (h c').1 (fun i => (F.map u).f i (x' i)) (fun i => (G.map u).f i (y' i))
      (fun i hi => by rw [Lim.borel_differential_map (s.naturality u).symm, A i hi, map_zero])
      fun i hi => by rw [Lim.borel_differential_map (t.naturality u).symm, B i hi, sq_apply (g.naturality u)]
    exact ⟨fun i => (a c').f i (w i), fun i hi => by rw [Lim.borel_differential_map (hs c'), hw i hi, ha.w, ex i (by omega)]⟩
  · obtain ⟨c, y', ey⟩ := (hb.lift (m + 1) y).exists
    have A := hb.eq m c (borel₂ p (t.app c) m y') (fun _ => 0) fun i hi => by rw [borel_differential_map_of_lt (ht c) ey (by omega), hy i hi, map_zero]
    obtain ⟨c', l, A⟩ := ((eventually_ge_atTop c).and A).exists
    have u := homOfLE l
    obtain ⟨x, w, hx, hw⟩ := (h c').2 (fun i => (G.map u).f i (y' i)) fun i hi => by rw [Lim.borel_differential_map (t.naturality u).symm, A i hi, map_zero]
    exact ⟨fun i => (a c').f i (x i), fun i => (b c').f i (w i), fun i hi => by rw [Lim.borel_differential_map (hs c'), hx i hi, map_zero],
      fun i hi => by rw [Lim.borel_differential_map (ht c'), ← sq_apply (hg c'), hw i hi, map_add, hb.w, ey i hi]⟩

variable {ι : Type} {U : Filter ι} {F G : ι → ChainComplex (ModuleCat.{0} R) ℕ}

structure IsRed (U : Filter ι) (F : ι → ChainComplex (ModuleCat.{0} R) ℕ) (q : ∀ i, (∀ c, (F c).X i) →ₗ[R] K.X i) : Prop where
  surj (i) : Function.Surjective (q i)
  eq (i x y) : q i x = q i y ↔ ∀ᶠ c in U, x c = y c
  d (i x) : K.d (i + 1) i (q _ x) = q i fun c => (F c).d (i + 1) i (x c)

lemma IsRed.borel₂ {q} (h : IsRed (K := K) U F q) {s : ∀ c, F c ⟶ F c} (hs : ∀ i x, σ.f i (q i x) = q i fun c => (s c).f i (x c)) (n)
    (x : ∀ i c, (F c).X i) (i) : borel₂ p σ n (fun i => q i (x i)) i = q i fun c => borel₂ p (s c) n (x · c) i := by
  rw [FiniteProjectiveDimension₂.borel₂, h.d, ← Lim.per_map (q i) (LinearMap.piMap fun c => ((s c).f i).hom) _ fun x => (hs i x).symm, ← map_zsmul, ← map_add]
  exact congrArg _ (funext fun c => congrArg (_ + ·) (Lim.per_map (LinearMap.proj (φ := fun c => (F c).X i) c)
    (LinearMap.piMap fun c => ((s c).f i).hom) ((s c).f i).hom (fun _ => rfl) _ _))

lemma IsRed.all {q} (h : IsRed (K := K) U F q) (N : ℕ) (x y : ∀ i c, (F c).X i) :
    (∀ i ≤ N, q i (x i) = q i (y i)) ↔ ∀ᶠ c in U, ∀ i ≤ N, x i c = y i c := by
  simp only [h.eq]; exact (Set.finite_Iic N).eventually_all.symm

lemma IsRed.zero {q} (h : IsRed (K := K) U F q) (N : ℕ) (x : ∀ i c, (F c).X i) :
    (∀ i ≤ N, q i (x i) = 0) ↔ ∀ᶠ c in U, ∀ i ≤ N, x i c = 0 := by simpa only [Pi.zero_apply, map_zero] using h.all N x 0

theorem borel_red {a b} (ha : IsRed (K := K) U F a) (hb : IsRed (K := L) U G b) (s : ∀ c, F c ⟶ F c) (t : ∀ c, G c ⟶ G c) (g : ∀ c, F c ⟶ G c)
    (hs : ∀ i x, σ.f i (a i x) = a i fun c => (s c).f i (x c)) (ht : ∀ i x, τ.f i (b i x) = b i fun c => (t c).f i (x c))
    (hg : ∀ i x, f.f i (a i x) = b i fun c => (g c).f i (x c)) (h : ∀ c, BorelHomologyInjective p (s c) (t c) n (g c) ∧ BorelHomologySurjective p (s c) (t c) m (g c)) :
    BorelHomologyInjective p σ τ n f ∧ BorelHomologySurjective p σ τ m f := by
  have A : Function.Surjective fun (x : ∀ i c, (F c).X i) i => a i (x i) := Function.Surjective.piMap ha.surj
  have B : Function.Surjective fun (x : ∀ i c, (G c).X i) i => b i (x i) := Function.Surjective.piMap hb.surj
  simp only [BorelHomologyInjective, BorelHomologySurjective, A.forall, B.forall, A.exists, B.exists, ha.borel₂ hs, hb.borel₂ ht, hg, ← map_add, ha.all, hb.all, ha.zero, hb.zero]
  constructor
  · choose! w hw using fun c => (h c).1
    exact fun x y hx hy => ⟨fun i c => w c (x · c) (y · c) i, (hx.and hy).mono fun c e => hw c _ _ e.1 e.2⟩
  · choose! x w hx hw using fun c => (h c).2
    exact fun y hy => ⟨fun i c => x c (y · c) i, fun i c => w c (y · c) i, hy.mono fun c e => hx c _ e, hy.mono fun c e => hw c _ e⟩

end ArtinAllFields.GammaSpaceModel.Lim
