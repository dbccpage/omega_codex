import Gln.GaussianModel.AllRanks.LefschetzLift.Defs
import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.Main

noncomputable section
namespace Grand.Lift
open CategoryTheory RamanujanBound Submodule ToricAlg.Sheaf

variable {U R : Type} {I : Type*} [AddCommGroup U] {𝒜 : ToricAlg U} [Ring R] [BigLength R]

theorem moduleLength_submodule_prod {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (X : Submodule R M) (Y : Submodule R N) :
    moduleLength R (X.prod Y) = moduleLength R X + moduleLength R Y :=
  .trans (moduleLength_congr ⟨⟨⟨fun x => (⟨_, x.2.1⟩, ⟨_, x.2.2⟩), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun x : X × Y => ⟨(x.1, x.2), x.1.2, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩)
    moduleLength_prod

abbrev pair (E F : 𝒜.Sheaf R) : 𝒜.Sheaf R where
  M := E.M × F.M
  act := (LinearMap.prodMapRingHom R _ _).comp (E.act.prod F.act)
  sec P := (E.sec P).prod (F.sec P)
  act_mem p q a m := ⟨E.act_mem p q a m.1, F.act_mem p q a m.2⟩
  exact := ⟨.zero, fun p q l => prod_mono (E.exact.mono p q l) (F.exact.mono p q l),
    fun p q r => (prod_mono (E.exact.sup p q r) (F.exact.sup p q r)).trans (prod_sup_prod ..).ge,
    fun p q r => (prod_inf_prod ..).trans_le (prod_mono (E.exact.inf p q r) (F.exact.inf p q r))⟩
  chi := E.chi + F.chi
  finite p := by simp [moduleLength_submodule_prod, E.finite p, F.finite p]
  len_sec p := by rw [moduleLength_submodule_prod, ENNReal.toReal_add (E.finite p) (F.finite p), E.len_sec p, F.len_sec p]; rfl

structure Sections (E : I → 𝒜.Sheaf R) (z : Chow U) (B : Val U → ℝ) where
  R' : Type
  [ring : Ring R']
  [algebra : Algebra ℚ R']
  [big : BigLength R']
  obj : I → ModuleCat.{0} R'
  map (i j) : (E i ⟶ E j) →+ obj i →ₗ[R'] obj j
  map_id (i x) : map i i (𝟙 _) x = x
  map_comp {i j k} {f g h} : (∀ x, lin g (lin f x) = lin h x) → ∀ x, map j k g (map i j f x) = map i k h x
  len (i) : (moduleLength R' (obj i)).toReal = (E i).chi z
  inj (i j) {f} : (∀ x ∈ (E i).sec B, lin f x = 0 → x = 0) → Function.Injective (map i j f)
  exact (i j k) {f g} : Short f g → ∀ y, map j k g y = 0 → ∃ x, map i j f x = y
  square (a b c d) (u : E c ⟶ E a) (u' : E c ⟶ E b) (v v') : (∀ x, lin v (lin u x) = lin v' (lin u' x)) → Function.Injective (lin u) →
    (∀ P, IsPolytope P → (∀ x ∈ (E a).sec P, ∀ y ∈ (E b).sec P, lin v x = lin v' y → ∃ w ∈ (E c).sec P, lin u w = x ∧ lin u' w = y) ∧
      ∀ w ∈ (E d).sec P, ∃ x ∈ (E a).sec P, ∃ y ∈ (E b).sec P, lin v x + lin v' y = w) →
    (∀ x y, map a d v x = map b d v' y → ∃ w, map c a u w = x) ∧ ∀ w, ∃ x y, map a d v x + map b d v' y = w

attribute [instance] Sections.ring Sections.algebra Sections.big

variable {z : Chow U} {B : Val U → ℝ}

theorem Realised.nonempty {I : Type} [Algebra ℚ R] (h : Realised 𝒜 z B) (E : I → 𝒜.Sheaf R) : Nonempty (Sections E z B) := by
  let E' : I ⊕ I × I → 𝒜.Sheaf R := Sum.elim E fun p => pair (E p.1) (E p.2)
  obtain ⟨C, Φ, _, len, mono, short⟩ := h R _ E'
  obtain ⟨L⟩ := nonempty_enlargement C
  let H := Φ ⋙ L.F
  let m (i j) : (E' i ⟶ E' j) →+ H.obj i →ₗ[L.R] H.obj j := .mk' (fun f => (H.map (X := i) (Y := j) (InducedCategory.homMk f)).hom) fun f g =>
    congrArg ModuleCat.Hom.hom (H.map_add (X := i) (Y := j) (f := InducedCategory.homMk f) (g := InducedCategory.homMk g))
  have comp (i j k) {f g h} (e : ∀ x, lin g (lin f x) = lin h x) (x) : m j k g (m i j f x) = m i k h x := by
    obtain rfl : f ≫ g = h := Subtype.ext (LinearMap.ext e)
    exact congr(ModuleCat.Hom.hom $((H.map_comp (X := i) (Y := j) (Z := k) (InducedCategory.homMk f) (InducedCategory.homMk g)).symm) x)
  have one (i x) : m i i (𝟙 _) x = x := congr(ModuleCat.Hom.hom $(H.map_id i) x)
  have ex (i j k) {f g} (s : Short f g) : (∀ y, m j k g y = 0 → ∃ x, m i j f x = y) ∧ Function.Surjective (m j k g) :=
    have t := (short (.mk (X₁ := i) (X₂ := j) (X₃ := k) (InducedCategory.homMk f) (InducedCategory.homMk g) (InducedCategory.hom_ext s.zero)) s).map_of_exact L.F
    ⟨(ShortComplex.moduleCat_exact_iff _).1 t.exact, t.moduleCat_surjective_g⟩
  have inj (i j) {f} (k : ∀ x ∈ (E' i).sec B, lin f x = 0 → x = 0) : Function.Injective (m i j f) :=
    (ModuleCat.mono_iff_injective _).1 (@Functor.map_mono _ _ _ _ L.F _ _ _ _ (@mono i j (InducedCategory.homMk f) k))
  clear_value m
  refine ⟨L.R, fun i => H.obj (.inl i), fun i j => m (.inl i) (.inl j), fun _ => one (.inl _), comp (.inl _) (.inl _) (.inl _),
    fun i => (congrArg _ (L.elen_obj _)).trans ((ENNReal.toReal_ofReal (len_nonneg _)).trans (len (.inl i))),
    fun i j => inj (.inl i) (.inl j), fun i j k _ _ s => (ex (.inl i) (.inl j) (.inl k) s).1, fun a b c d u u' v v' w i k => ?_⟩
  let f : E c ⟶ pair (E a) (E b) := ⟨(lin u).prod (-lin u'), fun r x => Prod.ext (u.2.1 r x) ((-u').2.1 r x), fun _ p x n => ⟨u.2.2 p x n, (-u').2.2 p x n⟩⟩
  let p₁ : pair (E a) (E b) ⟶ E a := ⟨.fst .., fun _ _ => rfl, fun _ _ _ n => n.1⟩
  let p₂ : pair (E a) (E b) ⟶ E b := ⟨.snd .., fun _ _ => rfl, fun _ _ _ n => n.2⟩
  let i₁ : E a ⟶ pair (E a) (E b) := ⟨.inl .., fun _ _ => Prod.ext rfl (map_zero ((E b).act _)).symm, fun _ _ _ n => ⟨n, zero_mem ((E b).sec _)⟩⟩
  let i₂ : E b ⟶ pair (E a) (E b) := ⟨.inr .., fun _ _ => Prod.ext (map_zero ((E a).act _)).symm rfl, fun _ _ _ n => ⟨zero_mem ((E a).sec _), n⟩⟩
  obtain ⟨e, s⟩ := ex (.inl c) (.inr (a, b)) (.inl d) (f := f) (g := p₁ ≫ v + p₂ ≫ v') ⟨
    Subtype.ext (LinearMap.ext fun x => show lin v (lin u x) + lin v' (-lin u' x) = 0 by simp [w x]),
    fun _ x _ e => i ((congrArg Prod.fst e).trans (map_zero _).symm),
    fun p y n (e : lin v y.1 + lin v' y.2 = 0) => ((k _ p).1 _ n.1 (-y.2) (neg_mem n.2) (by simpa [eq_neg_iff_add_eq_zero])).imp fun x h =>
      ⟨h.1, Prod.ext h.2.1 (neg_eq_iff_eq_neg.2 h.2.2)⟩,
    fun p y n => let ⟨x, r, x', r', e⟩ := (k _ p).2 y n; ⟨(x, x'), ⟨r, r'⟩, e⟩⟩
  refine ⟨fun x y q => ?_, fun y => ?_⟩
  · obtain ⟨t, e⟩ := e (m (.inl a) (.inr (a, b)) i₁ x - m (.inl b) (.inr (a, b)) i₂ y) <| (map_sub ..).trans <| sub_eq_zero.2 <|
      (comp (.inl a) _ (.inl d) (h := v) (fun x => show lin v x + lin v' 0 = lin v x by simp) x).trans
        (q.trans (comp (.inl b) _ (.inl d) (h := v') (fun x => show lin v 0 + lin v' x = lin v' x by simp) y).symm)
    refine ⟨t, (comp (.inl c) (.inr (a, b)) (.inl a) (f := f) (g := p₁) (h := u) (fun _ => rfl) t).symm.trans ?_⟩
    rw [e, map_sub, comp (.inl a) (.inr (a, b)) (.inl a) (f := i₁) (g := p₁) (h := 𝟙 _) fun _ => rfl,
      comp (.inl b) (.inr (a, b)) (.inl a) (f := i₂) (g := p₁) (h := 0) fun _ => rfl, one, map_zero]
    exact sub_zero x
  · obtain ⟨t, rfl⟩ := s y
    exact ⟨m (.inr (a, b)) (.inl a) p₁ t, m (.inr (a, b)) (.inl b) p₂ t,
      congr($(comp (.inr (a, b)) (.inl a) (.inl d) (h := p₁ ≫ v) (fun _ => rfl) t) + $(comp (.inr (a, b)) (.inl b) (.inl d) (h := p₂ ≫ v') (fun _ => rfl) t)).trans
        congr($((map_add (m (.inr (a, b)) (.inl d)) (p₁ ≫ v) (p₂ ≫ v')).symm) t)⟩

theorem Realised.nonempty_range {I : Type} [Algebra ℚ R] (h : Realised 𝒜 z B) (E : I → 𝒜.Sheaf R) : Nonempty (Sections (Subtype.val : Set.range E → _) z B) := by
  obtain ⟨H⟩ := h.nonempty E
  rw [← Set.comp_rangeSplitting]
  generalize Set.rangeSplitting E = f
  exact ⟨H.R', (H.obj <| f ·), fun i j => H.map (f i) (f j), fun _ => H.map_id _, H.map_comp, fun _ => H.len _, fun _ _ => H.inj _ _, fun _ _ _ => H.exact _ _ _,
    fun _ _ _ _ => H.square _ _ _ _⟩

end Grand.Lift
