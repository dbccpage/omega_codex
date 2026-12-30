import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.SheafOfUnits
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Devissage
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ExtendedKummerOperator
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.MultiplicativeGroup
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.AffineLineShriek
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {S T U V W X Y A : SmallScheme₂}
theorem gam_fn_comp (a : W ⟶ X) (b : X ⟶ Y) (t : Γ(Y, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  rw [fn, Scheme.Hom.comp_appTop]; rfl
theorem gam_fn_id (t : Γ(Y, ⊤)) : fn (𝟙 Y) t = t := by simp [fn]
theorem gam_A1_ex {f : A ⟶ S} {t : Γ(A, ⊤)} (h : IsAffineLineOver f t) (g : T ⟶ S) (s : Γ(T, ⊤)) :
    ∃ a : T ⟶ A, a ≫ f = g ∧ fn a t = s := by
  obtain ⟨a, ⟨h1, h2⟩, -⟩ := h T g fun _ => s
  exact ⟨a, h1, h2 ()⟩
theorem gam_A1_ext {f : A ⟶ S} {t : Γ(A, ⊤)} (h : IsAffineLineOver f t) (a b : T ⟶ A) (h1 : a ≫ f = b ≫ f)
    (h2 : fn a t = fn b t) : a = b :=
  (h T (b ≫ f) fun _ => fn b t).unique ⟨h1, fun _ => h2⟩ ⟨rfl, fun _ => rfl⟩
theorem gam_mem (a : T ⟶ A) (t : Γ(A, ⊤)) (x : T) : a x ∈ A.basicOpen t ↔ x ∈ T.basicOpen (fn a t) := by
  rw [← Scheme.preimage_basicOpen_top]; rfl
theorem gam_mem_of_unit (a : T ⟶ A) (t : Γ(A, ⊤)) (h : IsUnit (fn a t)) (x : T) : a x ∈ A.basicOpen t := by
  rw [gam_mem, T.basicOpen_of_isUnit h]; trivial
theorem gam_unit_of_mem (a : T ⟶ A) (t : Γ(A, ⊤)) (h : ∀ x, a x ∈ A.basicOpen t) : IsUnit (fn a t) := by
  apply T.toRingedSpace.isUnit_of_isUnit_germ
  intro x hx
  exact (T.mem_basicOpen_top _ x).1 ((gam_mem a t x).1 (h x))
theorem gam_lift (j : U ⟶ X) [IsOpenImmersion j] (a : T ⟶ X) (h : ∀ x, a x ∈ Set.range j) : ∃ b : T ⟶ U, b ≫ j = a :=
  ⟨IsOpenImmersion.lift j a (by rintro _ ⟨x, rfl⟩; exact h x), IsOpenImmersion.lift_fac _ _ _⟩
theorem P1.gam_eq (Q : P1 S) (c : T ⟶ Q.A) (c' : T ⟶ Q.A') (h : c ≫ Q.j ≫ Q.p = c' ≫ Q.j' ≫ Q.p)
    (h2 : fn c Q.t * fn c' Q.t' = 1) : c ≫ Q.j = c' ≫ Q.j' := by
  obtain ⟨b, hb⟩ := gam_lift Q.j' (c ≫ Q.j) fun x => by
    rw [Scheme.Hom.comp_apply]; exact (Q.ov _).2 (gam_mem_of_unit c _ (IsUnit.of_mul_eq_one _ h2) x)
  have := Q.inv T c b hb.symm
  rw [← hb, gam_A1_ext Q.a1' b c' (by rw [← h, reassoc_of% hb]) (by
    linear_combination (-fn b Q.t') * h2 + fn c' Q.t' * this)]
def gam_cov (u : U ⟶ X) (v : V ⟶ X) [IsOpenImmersion u] [IsOpenImmersion v]
    (cov : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v) : X.OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun b => Bool.rec U V b) (fun b => Bool.rec u v b)
    (fun x => (cov x).elim (fun ⟨y, h⟩ => ⟨false, y, h⟩) fun ⟨y, h⟩ => ⟨true, y, h⟩)
    (fun b => Bool.rec ‹IsOpenImmersion u› ‹IsOpenImmersion v› b)
theorem gam_glue (u : U ⟶ X) (v : V ⟶ X) [IsOpenImmersion u] [IsOpenImmersion v]
    (cov : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v) (a : U ⟶ Y) (b : V ⟶ Y)
    (h : ∀ (T : SmallScheme₂) (c : T ⟶ U) (d : T ⟶ V), c ≫ u = d ≫ v → c ≫ a = d ≫ b) : ∃ τ : X ⟶ Y, u ≫ τ = a ∧ v ≫ τ = b := by
  have H : ∀ x y, pullback.fst ((gam_cov u v cov).f x) ((gam_cov u v cov).f y) ≫
      (Bool.rec a b x : (gam_cov u v cov).X x ⟶ Y) = pullback.snd _ _ ≫ (Bool.rec a b y : (gam_cov u v cov).X y ⟶ Y) := by
    rintro (_ | _) (_ | _)
    · exact congrArg (· ≫ a) ((cancel_mono u).1 pullback.condition)
    · exact h _ _ _ pullback.condition
    · exact (h _ _ _ pullback.condition.symm).symm
    · exact congrArg (· ≫ b) ((cancel_mono v).1 pullback.condition)
  exact ⟨(gam_cov u v cov).glueMorphisms _ H, (gam_cov u v cov).ι_glueMorphisms _ H false,
    (gam_cov u v cov).ι_glueMorphisms _ H true⟩
theorem gam_ext (u : U ⟶ X) (v : V ⟶ X) [IsOpenImmersion u] [IsOpenImmersion v]
    (cov : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v) (a b : X ⟶ Y) (h : u ≫ a = u ≫ b) (h' : v ≫ a = v ≫ b) : a = b :=
  (gam_cov u v cov).hom_ext _ _ fun x => Bool.rec h h' x
theorem P1.gam_V (Q : P1 S) (s : Γ(S, ⊤)) : ∃ (V : SmallScheme₂) (ι σ : V ⟶ Q.A') (_ : IsOpenImmersion ι),
    (∀ x, x ∈ Set.range Q.j ∨ x ∈ Set.range (ι ≫ Q.j')) ∧ σ ≫ Q.j' ≫ Q.p = ι ≫ Q.j' ≫ Q.p ∧
    fn σ Q.t' * (1 + fn (ι ≫ Q.j' ≫ Q.p) s * fn ι Q.t') = fn ι Q.t' ∧
    ∀ (T : SmallScheme₂) (b : T ⟶ Q.A'), IsUnit (1 + fn (b ≫ Q.j' ≫ Q.p) s * fn b Q.t') → ∃ c : T ⟶ V, c ≫ ι = b := by
  let w : Γ(Q.A', ⊤) := 1 + fn (Q.j' ≫ Q.p) s * Q.t'
  have hw : ∀ (T : SmallScheme₂) (b : T ⟶ Q.A'), fn b w = 1 + fn (b ≫ Q.j' ≫ Q.p) s * fn b Q.t' := fun T b => by
    rw [gam_fn_comp b]; simp only [w, fn, map_add, map_mul, map_one]
  let ι := (Q.A'.basicOpen w).ι
  have hr : ∀ x, x ∈ Set.range ι ↔ x ∈ Q.A'.basicOpen w := fun x => by simp [ι]
  obtain ⟨r, hr'⟩ := (gam_unit_of_mem ι w fun x => (hr _).1 ⟨x, rfl⟩).exists_left_inv
  obtain ⟨σ, h1, h2⟩ := gam_A1_ex Q.a1' (ι ≫ Q.j' ≫ Q.p) (r * fn ι Q.t')
  refine ⟨_, ι, σ, inferInstance, fun x => ?_, h1, ?_, fun T b hb => gam_lift ι b fun x => (hr _).2 ?_⟩
  · obtain h | ⟨y, rfl⟩ := Q.cov x
    · exact .inl h
    have e : Q.A'.presheaf.Γgerm y w + -(Q.A'.presheaf.Γgerm y (fn (Q.j' ≫ Q.p) s) * Q.A'.presheaf.Γgerm y Q.t') = 1 := by
      simp only [w, map_add, map_mul, map_one]; ring
    obtain h | h := IsLocalRing.isUnit_or_isUnit_of_add_one e
    · obtain ⟨z, rfl⟩ := (hr y).2 ((Q.A'.mem_basicOpen_top _ y).2 h)
      exact .inr ⟨z, by simp⟩
    · exact .inl ((Q.ov' y).2 ((Q.A'.mem_basicOpen_top _ y).2 (isUnit_of_mul_isUnit_right ((IsUnit.neg_iff _).1 h))))
  · rw [h2, ← hw]; linear_combination fn ι Q.t' * hr'
  · exact gam_mem_of_unit b w (by rwa [hw]) x
theorem P1.gam_tau (Q : P1 S) (s : Γ(S, ⊤)) : ∃ τ : Q.P ⟶ Q.P, τ ≫ Q.p = Q.p ∧
    (∀ (T : SmallScheme₂) (a a' : T ⟶ Q.A), a' ≫ Q.j ≫ Q.p = a ≫ Q.j ≫ Q.p →
      fn a' Q.t = fn a Q.t + fn (a ≫ Q.j ≫ Q.p) s → a ≫ Q.j ≫ τ = a' ≫ Q.j) ∧
    ∀ (T : SmallScheme₂) (b b' : T ⟶ Q.A'), b' ≫ Q.j' ≫ Q.p = b ≫ Q.j' ≫ Q.p →
      fn b' Q.t' * (1 + fn (b ≫ Q.j' ≫ Q.p) s * fn b Q.t') = fn b Q.t' → b ≫ Q.j' ≫ τ = b' ≫ Q.j' := by
  obtain ⟨V, ι, σ', _, cov, h1, h2, h3⟩ := Q.gam_V s
  obtain ⟨σ, k1, k2⟩ := gam_A1_ex Q.a1 (Q.j ≫ Q.p) (Q.t + fn (Q.j ≫ Q.p) s)
  have k3 : ∀ (T : SmallScheme₂) (a : T ⟶ Q.A), fn (a ≫ σ) Q.t = fn a Q.t + fn (a ≫ Q.j ≫ Q.p) s := fun T a => by
    rw [gam_fn_comp, k2, gam_fn_comp a]; simp only [fn, map_add]
  have h4 : ∀ (T : SmallScheme₂) (d : T ⟶ V), fn (d ≫ σ') Q.t' * (1 + fn (d ≫ ι ≫ Q.j' ≫ Q.p) s * fn (d ≫ ι) Q.t') =
      fn (d ≫ ι) Q.t' := fun T d => by
    have := congrArg (fn d) h2
    simp only [gam_fn_comp d]; simpa only [fn, map_add, map_mul, map_one] using this
  obtain ⟨τ, e1, e2⟩ := gam_glue Q.j (ι ≫ Q.j') cov (σ ≫ Q.j) (σ' ≫ Q.j') fun T c d h => by
    have i := Q.inv T c (d ≫ ι) (by simpa using h)
    have e : c ≫ Q.j ≫ Q.p = d ≫ ι ≫ Q.j' ≫ Q.p := by rw [reassoc_of% h]
    have := Q.gam_eq (c ≫ σ) (d ≫ σ') (by simp only [Category.assoc, k1, h1, e]) (by
      rw [k3, e]
      linear_combination fn c Q.t * h4 T d + (1 - fn (d ≫ ι ≫ Q.j' ≫ Q.p) s * fn (d ≫ σ') Q.t') * i)
    simpa using this
  refine ⟨τ, gam_ext Q.j (ι ≫ Q.j') cov _ _ (by rw [reassoc_of% e1, k1]) (by rw [← Category.assoc, e2, Category.assoc, h1, Category.assoc]),
    fun T a a' w e => ?_, fun T b b' w e => ?_⟩
  · rw [e1, gam_A1_ext Q.a1 a' (a ≫ σ) (by simp [k1, w]) (by rw [e, k3]), Category.assoc]
  · have hu : (1 - fn (b ≫ Q.j' ≫ Q.p) s * fn b' Q.t') * (1 + fn (b ≫ Q.j' ≫ Q.p) s * fn b Q.t') = 1 := by
      linear_combination (-fn (b ≫ Q.j' ≫ Q.p) s) * e
    obtain ⟨c, rfl⟩ := h3 T b (IsUnit.of_mul_eq_one_right _ hu)
    have h5 := h4 T c
    simp only [Category.assoc] at hu e w e2 ⊢
    rw [e2, gam_A1_ext Q.a1' b' (c ≫ σ') (by simp [h1, w]) (by
      linear_combination (fn (c ≫ σ') Q.t' - fn b' Q.t') * hu +
        (1 - fn (c ≫ ι ≫ Q.j' ≫ Q.p) s * fn b' Q.t') * (e - h5)), Category.assoc]
theorem P1.gam_transl (Q : P1 S) (s : Γ(S, ⊤)) : ∃ (j₂ : Q.A' ⟶ Q.P) (_ : IsOpenImmersion j₂),
    IsAffineLineOver (Q.j ≫ Q.p) (Q.t - fn (Q.j ≫ Q.p) s) ∧ IsAffineLineOver (j₂ ≫ Q.p) Q.t' ∧ (∀ x, x ∈ Set.range Q.j ∨ x ∈ Set.range j₂) ∧
    (∀ x, Q.j x ∈ Set.range j₂ ↔ x ∈ Q.A.basicOpen (Q.t - fn (Q.j ≫ Q.p) s)) ∧
    (∀ x, j₂ x ∈ Set.range Q.j ↔ x ∈ Q.A'.basicOpen Q.t') ∧
    ∀ (T : SmallScheme₂) (a : T ⟶ Q.A) (a' : T ⟶ Q.A'), a ≫ Q.j = a' ≫ j₂ → fn a (Q.t - fn (Q.j ≫ Q.p) s) * fn a' Q.t' = 1 := by
  have inv : ∀ (s s' : Γ(S, ⊤)) (_ : s' = -s) (τ τ' : Q.P ⟶ Q.P), τ ≫ Q.p = Q.p →
      (∀ (T : SmallScheme₂) (a a' : T ⟶ Q.A), a' ≫ Q.j ≫ Q.p = a ≫ Q.j ≫ Q.p →
        fn a' Q.t = fn a Q.t + fn (a ≫ Q.j ≫ Q.p) s → a ≫ Q.j ≫ τ = a' ≫ Q.j) →
      (∀ (T : SmallScheme₂) (b b' : T ⟶ Q.A'), b' ≫ Q.j' ≫ Q.p = b ≫ Q.j' ≫ Q.p →
        fn b' Q.t' * (1 + fn (b ≫ Q.j' ≫ Q.p) s * fn b Q.t') = fn b Q.t' → b ≫ Q.j' ≫ τ = b' ≫ Q.j') →
      (∀ (T : SmallScheme₂) (a a' : T ⟶ Q.A), a' ≫ Q.j ≫ Q.p = a ≫ Q.j ≫ Q.p →
        fn a' Q.t = fn a Q.t + fn (a ≫ Q.j ≫ Q.p) s' → a ≫ Q.j ≫ τ' = a' ≫ Q.j) →
      (∀ (T : SmallScheme₂) (b b' : T ⟶ Q.A'), b' ≫ Q.j' ≫ Q.p = b ≫ Q.j' ≫ Q.p →
        fn b' Q.t' * (1 + fn (b ≫ Q.j' ≫ Q.p) s' * fn b Q.t') = fn b Q.t' → b ≫ Q.j' ≫ τ' = b' ≫ Q.j') →
      τ ≫ τ' = 𝟙 _ := by
    rintro s _ rfl τ τ' - a1 b1 a2 b2
    obtain ⟨V, ι, σ', _, cov, h1, h2, -⟩ := Q.gam_V s
    obtain ⟨σ, k1, k2⟩ := gam_A1_ex Q.a1 (Q.j ≫ Q.p) (Q.t + fn (Q.j ≫ Q.p) s)
    refine gam_ext Q.j (ι ≫ Q.j') cov _ _ ?_ ?_
    · have := a1 _ (𝟙 _) σ (by simp [k1]) (by simp [k2, gam_fn_id])
      have := a2 _ σ (𝟙 _) (by simp [k1]) (by rw [k1, k2, gam_fn_id]; simp only [fn, map_neg]; ring)
      simp only [Category.id_comp, Category.comp_id] at *
      rw [reassoc_of% ‹Q.j ≫ τ = _›, Category.assoc, this]
    · have e := b1 _ ι σ' h1 h2
      have := b2 _ σ' ι h1.symm (by rw [h1]; simp only [fn, map_neg] at *; linear_combination -h2)
      rw [Category.comp_id, Category.assoc, reassoc_of% e, this]
  obtain ⟨τ, p1, a1, b1⟩ := Q.gam_tau s
  obtain ⟨τ', p2, a2, b2⟩ := Q.gam_tau (-s)
  have i1 := inv s (-s) rfl τ τ' p1 a1 b1 a2 b2
  have i2 := inv (-s) s (neg_neg s).symm τ' τ p2 a2 b2 a1 b1
  have : IsIso τ := ⟨τ', i1, i2⟩
  have q1 : ∀ x, τ' (τ x) = x := fun x => by rw [← Scheme.Hom.comp_apply, i1]; rfl
  have q2 : ∀ x, τ (τ' x) = x := fun x => by rw [← Scheme.Hom.comp_apply, i2]; rfl
  obtain ⟨σ, k1, k2⟩ := gam_A1_ex Q.a1 (Q.j ≫ Q.p) (Q.t + fn (Q.j ≫ Q.p) s)
  obtain ⟨σ', l1, l2⟩ := gam_A1_ex Q.a1 (Q.j ≫ Q.p) (Q.t - fn (Q.j ≫ Q.p) s)
  have e1 := a1 _ (𝟙 _) σ (by simp [k1]) (by simp [k2, gam_fn_id])
  have e2 := a2 _ (𝟙 _) σ' (by simp [l1]) (by rw [l2, gam_fn_id, Category.id_comp]; simp only [fn, map_neg]; ring)
  rw [Category.id_comp] at e1 e2
  have f1 : ∀ x, τ (Q.j x) = Q.j (σ x) := fun x => by rw [← Scheme.Hom.comp_apply, e1, Scheme.Hom.comp_apply]
  have f2 : ∀ x, τ' (Q.j x) = Q.j (σ' x) := fun x => by rw [← Scheme.Hom.comp_apply, e2, Scheme.Hom.comp_apply]
  have r : ∀ x, x ∈ Set.range (Q.j' ≫ τ) ↔ τ' x ∈ Set.range Q.j' := fun x =>
    ⟨fun ⟨y, h⟩ => ⟨y, by rw [← h, Scheme.Hom.comp_apply, q1]⟩, fun ⟨y, h⟩ => ⟨y, by rw [Scheme.Hom.comp_apply, h, q2]⟩⟩
  have fs : ∀ (T : SmallScheme₂) (a : T ⟶ Q.A), fn a (Q.t - fn (Q.j ≫ Q.p) s) = fn a Q.t - fn (a ≫ Q.j ≫ Q.p) s := fun T a => by
    rw [gam_fn_comp a]; simp only [fn, map_sub]
  refine ⟨Q.j' ≫ τ, inferInstance, fun T g u => ?_, by simpa [p1] using Q.a1', fun x => ?_, fun x => ?_, fun x => ?_,
    fun T a a' h => ?_⟩
  · obtain ⟨a, h1, h2⟩ := gam_A1_ex Q.a1 g (u () + fn g s)
    refine ⟨a, ⟨h1, fun _ => by rw [fs, h1, h2]; ring⟩, fun b ⟨c1, c2⟩ => gam_A1_ext Q.a1 _ _ (c1.trans h1.symm) ?_⟩
    have := c2 ()
    rw [fs, c1] at this
    rw [h2, ← this]; ring
  · obtain ⟨y, h⟩ | h := Q.cov (τ' x)
    · exact .inl ⟨σ y, by rw [← f1, h, q2]⟩
    · exact .inr ((r x).2 h)
  · rw [r, f2, Q.ov, gam_mem, l2]
  · rw [← Q.ov', Scheme.Hom.comp_apply]
    exact ⟨fun ⟨y, h⟩ => ⟨σ' y, by rw [← f2, h, q1]⟩, fun ⟨y, h⟩ => ⟨σ y, by rw [← f1, h]⟩⟩
  · rw [← l2, ← gam_fn_comp]
    exact Q.inv T _ _ (by rw [Category.assoc, ← e2, reassoc_of% h, i1, Category.comp_id])
def P1.gam_swap (Q : P1 S) : P1 S :=
  { P := Q.P, p := Q.p, A := Q.A', j := Q.j', t := Q.t', A' := Q.A, j' := Q.j, t' := Q.t, a1 := Q.a1', a1' := Q.a1
    cov := fun x => (Q.cov x).symm, ov := Q.ov', ov' := Q.ov
    inv := fun T a a' h => (mul_comm _ _).trans (Q.inv T a' a h.symm) }
theorem P1.gam_inf (Q : P1 S) : ∃ z : S ⟶ Q.A', z ≫ Q.j' ≫ Q.p = 𝟙 S ∧ IsClosedImmersion z ∧
    IsClosedImmersion (z ≫ Q.j') ∧ Set.range (z ≫ Q.j') = (Set.range Q.j)ᶜ ∧ Set.range z = SectionZeroSet Q.t' := by
  obtain ⟨i, h1, h2, h3⟩ := Q.exists_inf
  obtain ⟨z, rfl⟩ := gam_lift Q.j' i fun x => (Q.cov _).resolve_left (by
    have : i x ∈ (Set.range Q.j)ᶜ := h3 ▸ ⟨x, rfl⟩
    exact this)
  refine ⟨z, by simpa using h1, IsClosedImmersion.of_comp z Q.j', h2, h3, Set.ext fun y => ?_⟩
  have : y ∈ SectionZeroSet Q.t' ↔ Q.j' y ∈ (Set.range Q.j)ᶜ := not_congr (Q.ov' y).symm
  rw [this, ← h3]
  exact ⟨fun ⟨x, h⟩ => ⟨x, by rw [Scheme.Hom.comp_apply, h]⟩,
    fun ⟨x, h⟩ => ⟨x, Q.j'.injective (by rw [← Scheme.Hom.comp_apply, h])⟩⟩
theorem gam_irr {Ω : Type} [Field Ω] {f : A ⟶ Sp Ω} {t : Γ(A, ⊤)} (h : IsAffineLineOver f t) : IrreducibleSpace A := by
  obtain ⟨a, h1, h2⟩ := gam_A1_ex h (specMapOfRingHom₂ (algebraMap Ω (Polynomial Ω)))
    ((Scheme.ΓSpecIso (.of (Polynomial Ω))).inv Polynomial.X)
  obtain ⟨b, k1, k2⟩ := gam_A1_ex (isA1_spec Ω) f t
  have e : b ≫ a = 𝟙 _ := gam_A1_ext h _ _ (by simp [h1, k1]) (by rw [gam_fn_comp, h2, k2, gam_fn_id])
  have : Function.Surjective a := fun x => ⟨b x, by rw [← Scheme.Hom.comp_apply, e]; rfl⟩
  exact this.irreducibleSpace a.continuous
theorem gam_prim_unit {R : Type} [CommRing R] {l k : ℕ} (hl : l.Prime) (hk : 0 < k) {ζ : R} (h : Prim (l ^ k) ζ) :
    IsUnit (l : R) := by
  by_contra hn
  obtain ⟨m, hm, hlm⟩ := exists_max_ideal_of_mem_nonunits hn
  let := Ideal.Quotient.field m
  have := Fact.mk hl
  have : CharP (R ⧸ m) l := (CharP.charP_iff_prime_eq_zero hl).2 (by
    rw [← map_natCast (Ideal.Quotient.mk m)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hlm)
  obtain ⟨h1, h2⟩ := h.map (Ideal.Quotient.mk m)
  have h3 := (h2 1 one_pos (Nat.one_lt_pow hk.ne' hl.one_lt)).pow (l ^ k)
  rw [sub_pow_char_pow, pow_one, h1, one_pow, sub_self] at h3
  exact not_isUnit_zero h3
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace DerivedArrowOver
variable {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {J : D Λ W} {K K' : D Λ X} {L L' : D Λ Y} {M : D Λ Z}
theorem gam_asc (α : DerivedArrowOver e k J K) (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) (fg : X ⟶ Z) (b : ℤ) {ef efg} {a c : ℤ}
    {h₁ : e ≫ f = ef} {h₃ : ef ≫ g = efg} {k₁ : k + n = a} {k₃ : a + m = c}
    (h₂ : f ≫ g = fg := by first | assumption | (simp; done) | (simp [*]; done)) (k₂ : n + m = b := by omega) :
    (α.comp φ ef a h₁ k₁).comp ψ efg c h₃ k₃ = α.comp (φ.comp ψ fg b h₂ k₂) efg c (by rw [← h₂, ← h₃, ← h₁]; simp)
      (by omega) := comp_assoc α φ ψ h₁ h₂ h₃ k₁ k₂ k₃
theorem comp_assoc_symm_of_eq (α : DerivedArrowOver e k J K) (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) (ef : W ⟶ Y) (a : ℤ) {fg efg} {b c : ℤ}
    {h₂ : f ≫ g = fg} {h₃ : e ≫ fg = efg} {k₂ : n + m = b} {k₃ : k + b = c}
    (h₁ : e ≫ f = ef := by first | assumption | (simp; done) | (simp [*]; done)) (k₁ : k + n = a := by omega) :
    α.comp (φ.comp ψ fg b h₂ k₂) efg c h₃ k₃ = (α.comp φ ef a h₁ k₁).comp ψ efg c (by rw [← h₃, ← h₂, ← h₁]; simp)
      (by omega) := (comp_assoc α φ ψ h₁ h₂ _ k₁ k₂ _).symm
def gam_L (φ : DerivedArrowOver f n K L) (g : Y ⟶ Z) (M : D Λ Z) (fg : X ⟶ Z) (m k : ℤ) (h : f ≫ g = fg := by simp)
    (hk : n + m = k := by omega) : DerivedArrowOver g m L M →ₗ[Λ] DerivedArrowOver fg k K M where
  toFun ψ := φ.comp ψ fg k
  map_add' _ _ := comp_add _ _ _ _ _
  map_smul' _ _ := comp_smul _ _ _ _ _
def gam_R (ψ : DerivedArrowOver g m L M) (f : X ⟶ Y) (K : D Λ X) (fg : X ⟶ Z) (n k : ℤ) (h : f ≫ g = fg := by simp)
    (hk : n + m = k := by omega) : DerivedArrowOver f n K L →ₗ[Λ] DerivedArrowOver fg k K M where
  toFun φ := φ.comp ψ fg k
  map_add' _ _ := add_comp _ _ _ _ _
  map_smul' _ _ := smul_comp _ _ _ _ _
theorem gam_act_l (α : DerivedArrowOver (𝟙 X) k K' K) (φ : DerivedArrowOver f m K L) (c : EtaleHypercohomology L n) (a : ℤ) {b d : ℤ} {h₁ : k + m = d}
    {h₂ : d + n = b} {h} (h₃ : m + n = a := by omega) :
    (α.comp φ f d h h₁).act c b h₂ = α.comp (φ.act c a h₃) (𝟙 X) b (Category.id_comp _) (by omega) := by
  rw [← act_act α φ c h h₃ (by omega) h₁, act_id_map]
theorem gam_act_r (φ : DerivedArrowOver f m K L) (α : DerivedArrowOver (𝟙 Y) k L L') (c : EtaleHypercohomology L' n) (a : ℤ) {b d : ℤ} {h₁ : m + k = d}
    {h₂ : d + n = b} {h} (h₃ : k + n = a := by omega) :
    (φ.comp α f d h h₁).act c b h₂ = φ.act (α.comp c (𝟙 Y) a (Category.id_comp _) h₃) b (by omega) := by
  rw [← act_act φ α c h h₃ (by omega) h₁, act_id_map α]
theorem IsCartesianOfDegree.gam_bij {α : DerivedArrowOver (𝟙 X) k K' K} (h : α.IsCartesianOfDegree) (f : X ⟶ Y) (m a : ℤ) (hk : k + m = a) (L : D Λ Y) :
    Function.Bijective fun ψ : DerivedArrowOver f m K L => α.comp ψ f a :=
  ((isPush_iff_isCartesianOfDegree α).2 h).bij f f (by simp) m a hk L
theorem IsCartesianOfDegree.gam_fac {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree) (e : W ⟶ X) {ef : W ⟶ Y} {k : ℤ} (m : ℤ) {J : D Λ W}
    (ψ : DerivedArrowOver ef k J L) (h : e ≫ f = ef := by first | assumption | (simp; done) | (simp [*]; done))
    (hk : m + n = k := by omega) : ∃ α : DerivedArrowOver e m J K, α.comp φ ef k = ψ ∧ (ψ.IsCartesianOfDegree → α.IsCartesianOfDegree) := by
  obtain ⟨α, rfl⟩ := (hφ.bij e ef h m k hk J).2 ψ
  exact ⟨α, rfl, fun h => IsCartesianOfDegree.of_comp _ _ h hφ⟩
theorem IsCartesianOfDegree.gam_inj {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree) {e : W ⟶ X} (ef : W ⟶ Y) {m : ℤ} (k : ℤ) {J : D Λ W}
    {α α' : DerivedArrowOver e m J K} (h : e ≫ f = ef) (hk : m + n = k) (w : α.comp φ ef k = α'.comp φ ef k) : α = α' :=
  (hφ.bij e ef h m k hk J).1 w
end DerivedArrowOver
namespace Tri
variable {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) (M : D Λ X)
theorem gam_ex₂ (n : ℤ) : Function.Exact (T.a.gam_L (𝟙 X) M (𝟙 X) n n) (T.b.gam_L (𝟙 X) M (𝟙 X) n n) := fun x =>
  ⟨T.ex₂ n M x, by
    rintro ⟨y, rfl⟩
    exact (DerivedArrowOver.comp_assoc_symm_of_eq T.b T.a y (𝟙 X) 0).trans (by rw [T.b_a, DerivedArrowOver.zero_comp])⟩
theorem gam_ex₃ (n k : ℤ) (h : 1 + n = k) :
    Function.Exact (T.b.gam_L (𝟙 X) M (𝟙 X) n n) (T.c.gam_L (𝟙 X) M (𝟙 X) n k) := fun x =>
  ⟨T.ex₃ n k h M x, by
    rintro ⟨y, rfl⟩
    exact (DerivedArrowOver.comp_assoc_symm_of_eq T.c T.b y (𝟙 X) 1).trans (by rw [T.c_b, DerivedArrowOver.zero_comp])⟩
theorem gam_ex₁ (n k : ℤ) (h : 1 + n = k) :
    Function.Exact (T.c.gam_L (𝟙 X) M (𝟙 X) n k) (T.a.gam_L (𝟙 X) M (𝟙 X) k k) := fun x =>
  ⟨T.ex₁ n k h M x, by
    rintro ⟨y, rfl⟩
    exact (DerivedArrowOver.comp_assoc_symm_of_eq T.a T.c y (𝟙 X) 1).trans (by rw [T.a_c, DerivedArrowOver.zero_comp])⟩
end Tri
section dev
variable (f : X ⟶ Y) {B : D Λ X} {d : ℤ} (β : DerivedArrowOver (𝟙 X) d (done Λ X) B)
variable {f} in
def gam_map {K : D Λ X} {M : D Λ Y} {m : ℤ} (χ : DerivedArrowOver f m K M) (n a k : ℤ) (h : m + n = a) (h' : a + d = k) :
    EtaleHypercohomology M n →ₗ[Λ] DerivedArrowOver (𝟙 X) k K B := β.gam_R (𝟙 X) K (𝟙 X) a k ∘ₗ χ.actLinearMap n a
def gam_B (M : D Λ Y) (n : ℤ) : Prop := ∀ k h, Function.Bijective (gam_map β (DerivedArrowOver.cartesianArrow f M) n n k (zero_add n) h)
variable {f β}
theorem gam_map_apply {K : D Λ X} {M : D Λ Y} {m : ℤ} (χ : DerivedArrowOver f m K M) (n a k : ℤ) (h : m + n = a) (h' : a + d = k) (c) :
    gam_map β χ n a k h h' c = (χ.act c a).comp β (𝟙 X) k := rfl
theorem gam_B_iff {K : D Λ X} {M : D Λ Y} {m : ℤ} {χ : DerivedArrowOver f m K M} (hχ : χ.IsCartesianOfDegree) (n a k : ℤ) (h h') :
    Function.Bijective (gam_map β χ n a k h h') ↔ gam_B f β M n := by
  obtain ⟨α, rfl, hα⟩ := (DerivedArrowOver.cart_isCartesianOfDegree f M).gam_fac (𝟙 X) m χ
  have e : ⇑(gam_map β (α.comp (DerivedArrowOver.cartesianArrow f M) f m) n a k h h') = (fun ψ => α.comp ψ (𝟙 X) k) ∘
      gam_map β (DerivedArrowOver.cartesianArrow f M) n n (n + d) (zero_add n) rfl := funext fun c => by
    simp only [Function.comp, gam_map_apply]
    rw [DerivedArrowOver.gam_act_l _ _ _ n, DerivedArrowOver.gam_asc _ _ β (𝟙 X) (n + d)]
  rw [e, ((hα hχ).gam_bij (𝟙 X) (n + d) k (by omega) B).of_comp_iff']
  exact ⟨fun H k hk => by subst hk; exact H, fun H => H _ _⟩
theorem gam_B_iso {M M' : D Λ Y} {e : ℤ} {a : DerivedArrowOver (𝟙 Y) e M M'} (ha : a.IsCartesianOfDegree) (n n' : ℤ) (h : e + n' = n) :
    gam_B f β M n ↔ gam_B f β M' n' := by
  rw [← gam_B_iff (β := β) (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree f M) ha (fg := f) (k := e) (by simp) (by simp)) n' n (n + d) h rfl,
    ← gam_B_iff (β := β) (DerivedArrowOver.cart_isCartesianOfDegree f M) n n (n + d) (by simp) rfl,
    ← Function.Bijective.of_comp_iff _ (ha.gam_bij (𝟙 Y) n' n h (done Λ Y))]
  refine iff_of_eq (congrArg _ (funext fun c => ?_))
  simp only [Function.comp, gam_map_apply]
  rw [DerivedArrowOver.gam_act_r _ _ _ n]
theorem gam_B_five {M₁ M₂ M₃ : D Λ Y} (T : Tri M₁ M₂ M₃) (n : ℤ) (h₁ : gam_B f β M₃ (n - 1)) (h₂ : gam_B f β M₁ n)
    (h₄ : gam_B f β M₃ n) (h₅ : gam_B f β M₁ (n + 1)) : gam_B f β M₂ n := by
  obtain ⟨T', A⟩ := Tri.exists_pull T f _ _ _ (DerivedArrowOver.cart_isCartesianOfDegree f M₁) (DerivedArrowOver.cart_isCartesianOfDegree f M₂) (DerivedArrowOver.cart_isCartesianOfDegree f M₃)
  intro k hk
  have sq : ∀ {M M' : D Λ Y} {e : ℤ} (a : DerivedArrowOver (𝟙 Y) e M' M) (a' : DerivedArrowOver (𝟙 X) e ((derivedEtalePullback Λ f).obj M') ((derivedEtalePullback Λ f).obj M)),
      a'.comp (DerivedArrowOver.cartesianArrow f M) f e = (DerivedArrowOver.cartesianArrow f M').comp a f e → ∀ (n k n' k' : ℤ) (h h') (u : e + n = n') (u' : e + k = k'),
      (a'.gam_L (𝟙 X) B (𝟙 X) k k').comp (gam_map β (DerivedArrowOver.cartesianArrow f M) n n k (zero_add n) h) =
        (gam_map β (DerivedArrowOver.cartesianArrow f M') n' n' k' (zero_add n') h').comp (a.gam_L (𝟙 Y) (done Λ Y) (𝟙 Y) n n') := by
    intro M M' e a a' w n k n' k' h h' u u'
    ext c
    show a'.comp (((DerivedArrowOver.cartesianArrow f M).act c n).comp β (𝟙 X) k) (𝟙 X) k' =
      ((DerivedArrowOver.cartesianArrow f M').act (a.comp c (𝟙 Y) n') n').comp β (𝟙 X) k'
    rw [DerivedArrowOver.comp_assoc_symm_of_eq a' _ β (𝟙 X) n', ← DerivedArrowOver.gam_act_l a' _ c n (d := e) (h₁ := by omega) (h₂ := u) (h := by simp), w,
      DerivedArrowOver.gam_act_r _ _ _ n']
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _
    (sq T.c T'.c A.c (n - 1) (k - 1) n k (by omega) hk (by omega) (by omega))
    (sq T.a T'.a A.a n k n k hk hk (by omega) (by omega)) (sq T.b T'.b A.b n k n k hk hk (by omega) (by omega))
    (sq T.c T'.c A.c n k (n + 1) (k + 1) hk (by omega) (by omega) (by omega))
    (T.gam_ex₁ _ _ _ (by omega)) (T.gam_ex₂ _ _) (T.gam_ex₃ _ _ _ (by omega))
    (T'.gam_ex₁ _ _ _ (by omega)) (T'.gam_ex₂ _ _) (T'.gam_ex₃ _ _ _ (by omega))
    (h₁ _ _).2 (h₂ _ _) (h₄ _ _) (h₅ _ _).1
theorem gam_B_zero [B.IsLE 0] (M : D Λ Y) (a n : ℤ) [M.IsGE a] (h : n < a) (h' : n + d < a) : gam_B f β M n := by
  intro k hk
  have := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree f M) a a (by simp)
  have h1 : ∀ x : EtaleHypercohomology M n, x = 0 := fun x => x.eq_zero_of_le a 0 (by omega)
  have h2 : ∀ x : DerivedArrowOver (𝟙 X) k ((derivedEtalePullback Λ f).obj M) B, x = 0 := fun x => x.eq_zero_of_le a 0 (by omega)
  exact ⟨fun x y _ => (h1 x).trans (h1 y).symm, fun y => ⟨0, (h2 _).trans (h2 y).symm⟩⟩
theorem gamB_of_bdd_of_forall_single [B.IsLE 0] (H : ∀ F n, gam_B f β ((singleTerm₂ Λ Y).obj F) n) (M : D Λ Y) (hM : Bdd M) (n : ℤ) :
    gam_B f β M n := by
  obtain ⟨a, ha⟩ := hM
  obtain ⟨M₁, M₃, T, h1, h3, h4, -⟩ := exists_trunc M (n + |d|)
  have := h4 a ha
  have h : ∀ n, gam_B f β M₁ n := devissage_bounded (fun K => ∀ n, gam_B f β K n)
    (fun e a ha => ⟨fun H n => (gam_B_iso ha (e + n) n rfl).1 (H _), fun H n => (gam_B_iso ha n (n - e) (by omega)).2 (H _)⟩)
    (fun T h₁ h₃ n => gam_B_five T n (h₃ _) (h₁ _) (h₃ _) (h₁ _)) H M₁ a (n + |d|)
  have := le_abs_self d
  have := abs_nonneg d
  exact gam_B_five T n (gam_B_zero M₃ (n + |d| + 1) _ (by omega) (by omega)) (h _)
    (gam_B_zero M₃ (n + |d| + 1) _ (by omega) (by omega)) (h _)
end dev
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂} {l k : ℕ}
theorem bijective_comp_of_isExt0 {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L} (h : φ.IsExt0)
    {M : D Λ Y} {M' : D Λ X} {χ : DerivedArrowOver j 0 M' M} (hχ : χ.IsCartesianOfDegree) (n : ℤ) :
    Function.Bijective fun a : DerivedArrowOver (𝟙 Y) n M L => χ.comp a j n := by
  have H : ∀ b : DerivedArrowOver (𝟙 X) n M' K, ∃! a : DerivedArrowOver (𝟙 Y) n M L, χ.comp a j n = b.comp φ j n := fun b => by
    have := h.bij (e := 𝟙 Y) (j' := j) (e' := 𝟙 X) IsPullback.of_id_snd χ hχ n b
    have g : ∀ (je : X ⟶ Y) (h₁ : j ≫ 𝟙 Y = je) (h₂ : 𝟙 X ≫ j = je),
        ∃! a : DerivedArrowOver (𝟙 Y) n M L, χ.comp a je n h₁ = b.comp φ je n h₂ := by
      intro je h₁ h₂; subst h₁; exact this
    exact g j _ _
  refine (Function.bijective_iff_existsUnique _).2 fun y => ?_
  obtain ⟨b, rfl, -⟩ := h.1.gam_fac (𝟙 X) n y
  exact H b
theorem gam_lc (g : X ⟶ Y) [PreconnectedSpace X] [PreconnectedSpace Y] [Nonempty X] (N : ModuleCat.{0} Λ) (q : ℤ := 0)
    (hq : q = 0 := by rfl) : Function.Bijective fun c : EtaleHypercohomology _ q => (DerivedArrowOver.cst g N).act c q := by
  subst hq
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨fun c c' h => (lcEquiv Y N).injective (LocallyConstant.ext fun y => ?_), fun c =>
    ⟨(lcEquiv Y N).symm (LocallyConstant.const _ (lcEquiv X N c x)),
      (lcEquiv X N).injective (LocallyConstant.ext fun y => ?_)⟩⟩
  · rw [LocallyConstant.apply_eq_of_preconnectedSpace _ y (g x), LocallyConstant.apply_eq_of_preconnectedSpace _ y (g x),
      ← lcEquiv_act, ← lcEquiv_act]
    exact congrArg (lcEquiv X N · x) h
  · rw [lcEquiv_act, LinearEquiv.apply_symm_apply, LocallyConstant.apply_eq_of_preconnectedSpace _ y x]; rfl
theorem gam_neg (F : Sh Λ X) (n : ℤ) (h : n < 0) (x : EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n) : x = 0 := x.eq_zero_of_le 0 0 (by omega)
theorem bijective_of_forall_eq_zero {A B : Type*} [Zero A] [Zero B] (f : A → B) (h1 : ∀ x : A, x = 0) (h2 : ∀ x : B, x = 0) :
    Function.Bijective f := ⟨fun x y _ => (h1 x).trans (h1 y).symm, fun y => ⟨0, (h2 _).trans (h2 y).symm⟩⟩
theorem DerivedArrowOver.IsCartesianOfDegree.gam_acyc {n : ℤ} {K K' : D Λ X} {α : DerivedArrowOver (𝟙 X) n K K'} (h : α.IsCartesianOfDegree) : α.Acyc :=
  ((DerivedArrowOver.isPush_iff_isCartesianOfDegree α).2 h).acyc
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
theorem gam_const (F : Sh Λ (Sp Ω)) : ∃ (N : ModuleCat.{0} Λ)
    (a : DerivedArrowOver (𝟙 _) 0 ((singleTerm₂ Λ _).obj ((cst Λ _).obj N)) ((singleTerm₂ Λ _).obj F)), a.IsCartesianOfDegree := by
  have := cst_isEquivalence (Λ := Λ) (Ω := Ω)
  obtain ⟨N, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := cst Λ (Sp Ω)) F
  exact ⟨N, DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map e.inv), (DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance⟩
theorem gam_pt (F : Sh Λ (Sp Ω)) (n : ℤ) (h : n ≠ 0) (x : EtaleHypercohomology ((singleTerm₂ Λ _).obj F) n) : x = 0 := by
  obtain h | h := h.lt_or_gt
  · exact gam_neg F n h x
  · exact ((isLE_iff_hypercohomology _ 0).1 inferInstance n h).elim _ _
variable [hΛ : Coef Λ l k] (hl : (l : Ω) ≠ 0) {A : SmallScheme₂} {f : A ⟶ Sp Ω} {t : Γ(A, ⊤)} (h : IsAffineLineOver f t)
include hΛ hl h
theorem HH_cst_eq_zero_of_ne_zero (N : ModuleCat.{0} Λ) (n : ℤ) (hn : n ≠ 0) (x : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((cst Λ A).obj N)) n) : x = 0 := by
  obtain h' | h' := hn.lt_or_gt
  · exact gam_neg _ n h' x
  · exact (subsingleton_cohomology_const_affineLine hl h N n h').elim _ _
theorem gam_acycMap : AcycMap Λ f := acycMap_of_sheaf f fun F => by
  obtain ⟨N, a, ha⟩ := gam_const F
  have := gam_irr h
  obtain ⟨α, e, hα⟩ := (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cst_isCartesianOfDegree (f := f) N) ha (fg := f) (k := 0) (by simp) (by simp)).gam_fac
    (𝟙 A) 0 (DerivedArrowOver.cartesianArrow f _)
  rw [← e]
  refine (hα (DerivedArrowOver.cart_isCartesianOfDegree _ _)).gam_acyc.comp (DerivedArrowOver.Acyc.comp (fun n k hk => ?_) ha.gam_acyc _ _) _ _
  obtain rfl : n = k := by omega
  by_cases hn : n = 0
  · subst hn; exact gam_lc f N
  · exact bijective_of_forall_eq_zero _ (gam_pt _ n hn) (HH_cst_eq_zero_of_ne_zero hl h N n hn)
theorem gamB_bet_of_bdd {ζ : Γ(A, ⊤)} (hζ : Prim (l ^ k) ζ) {J P : D Λ A} (R : Tri J (done Λ A) P) (hρ : IsRes (SectionZeroSet t) R.b)
    (M : D Λ (Sp Ω)) (hM : Bdd M) (n : ℤ) : gam_B f (kummerGysinArrow (l ^ k) hζ t hρ) M n := by
  have := hρ.isLE 0
  refine gamB_of_bdd_of_forall_single (fun F n => ?_) M hM n
  obtain ⟨N, a, ha⟩ := gam_const F
  rw [← gam_B_iso ha n n (by simp), ← gam_B_iff (DerivedArrowOver.cst_isCartesianOfDegree N) n n (n + 2) (by simp) rfl]
  have := gam_irr h
  let G : SmallScheme₂ := A.basicOpen t
  let j : G ⟶ A := (A.basicOpen t).ι
  have hj : Set.range j = A.basicOpen t := (A.basicOpen t).range_ι
  have hu : IsUnit (fn j t) := gam_unit_of_mem j t fun x => by
    have : j x ∈ Set.range j := ⟨x, rfl⟩
    rwa [hj] at this
  obtain ⟨o, -, ho⟩ := gam_A1_ex h (𝟙 _) 1
  obtain ⟨x₀, -⟩ : o (IsLocalRing.closedPoint Ω) ∈ Set.range j := by
    rw [hj]; exact gam_mem_of_unit o t (ho ▸ isUnit_one) _
  have : Nonempty G := ⟨x₀⟩
  have : IrreducibleSpace G := j.isOpenEmbedding.irreducibleSpace
  have hs : IsSub (Set.range j)ᶜ R.a := by rw [hj]; exact R.isSub_iff_isRes.2 hρ
  have he := hs.isExt0 j (DerivedArrowOver.cst_isCartesianOfDegree (f := j) (.of Λ Λ))
  set e := (DerivedArrowOver.u j).comp R.a j 0 with he'
  have E1 := fun q => bijective_comp_of_isExt0 he (DerivedArrowOver.cst_isCartesianOfDegree (f := j) N) q
  have E2 := fun q => he.1.bij (𝟙 G) j (by simp) q q (by simp) ((singleTerm₂ Λ _).obj ((cst Λ G).obj N))
  have r : ∀ q (c : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((cst Λ A).obj N)) q), (DerivedArrowOver.cst j N).comp (c.comp R.a (𝟙 A) q) j q =
      ((DerivedArrowOver.cst j N).act c q).comp e j q := fun q c => by
    rw [he', DerivedArrowOver.comp_assoc_symm_of_eq _ (DerivedArrowOver.u j) R.a j q, DerivedArrowOver.act_comp_u, DerivedArrowOver.gam_asc _ c R.a (𝟙 A) q]
  by_cases hn : n = 0
  · subst hn
    obtain ⟨κ, hκ⟩ := (bijective_comp_of_isExt0 he he.1 1).2 ((kap (l ^ k) (hζ.fn j) hu _).comp e j 1)
    simp only at hκ
    have b1 : Function.Bijective fun y : DerivedArrowOver (𝟙 A) 1 ((singleTerm₂ Λ _).obj ((cst Λ A).obj N)) J => y.comp R.c (𝟙 A) 2 := by
      refine ⟨(injective_iff_map_eq_zero (R.c.gam_R (𝟙 A) _ (𝟙 A) 1 2)).2 fun y hy => ?_, fun x =>
        R.triangle_coexact_third (𝟙 A) 1 2 rfl _ x (HH_cst_eq_zero_of_ne_zero hl h N 2 (by omega) _)⟩
      obtain ⟨c, rfl⟩ := R.hom_pullback_exact_one (𝟙 A) 1 2 rfl _ y hy
      rw [HH_cst_eq_zero_of_ne_zero hl h N 1 (by omega) c, DerivedArrowOver.zero_comp]
    have b2 : Function.Bijective fun c : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((cst Λ A).obj N)) 0 =>
        (c.comp R.a (𝟙 A) 0).comp κ (𝟙 A) 1 := by
      rw [← (E1 1).of_comp_iff']
      convert (E2 1).comp ((bijective_kap_act_const_Gm hl h N j hj (hζ.fn j) hu).comp (gam_lc j N)) using 1
      funext c
      simp only [Function.comp]
      rw [DerivedArrowOver.comp_assoc_symm_of_eq _ _ κ j 0, r, DerivedArrowOver.gam_asc _ e κ j 1, hκ, DerivedArrowOver.act_id_map,
        DerivedArrowOver.comp_assoc_symm_of_eq _ _ e (𝟙 G) 1]
      have := kap_nat (hζ.fn j) hu ((DerivedArrowOver.cst j N).act c 0) (hζ.fn j) hu (gam_fn_id _).symm (gam_fn_id _).symm
      rw [Int.negOnePow_zero, one_smul] at this
      exact congrArg (DerivedArrowOver.comp · e j 1) this.symm
    show Function.Bijective (gam_map (kummerGysinArrow (l ^ k) hζ t hρ) (DerivedArrowOver.cst f N) 0 0 2 rfl rfl)
    convert b1.comp (b2.comp (gam_lc f N)) using 1
    funext c
    simp only [Function.comp, gam_map_apply]
    rw [bet_eq_triangle_comp hζ t R hρ j hj hu e he.1 κ hκ, DerivedArrowOver.gam_asc _ κ R.c (𝟙 A) 2, DerivedArrowOver.gam_asc _ R.a _ (𝟙 A) 2]
  · refine bijective_of_forall_eq_zero _ (gam_pt _ n hn) fun x => ?_
    have h0 : x.comp R.b (𝟙 A) (n + 2) = 0 := by
      by_cases h2 : n + 2 = 0
      · apply (gam_lc j N _ h2).1; apply (E2 _).1
        simp only
        rw [← r, ← r, DerivedArrowOver.gam_asc x R.b R.a (𝟙 A) 0, R.b_a]; simp
      · exact HH_cst_eq_zero_of_ne_zero hl h N _ h2 _
    obtain ⟨y, rfl⟩ := R.triangle_coexact_third (𝟙 A) (n + 1) (n + 2) (by omega) _ x h0
    obtain ⟨c, rfl⟩ : ∃ c : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((cst Λ A).obj N)) (n + 1), c.comp R.a (𝟙 A) (n + 1) = y := by
      obtain ⟨b, hb⟩ := (E2 (n + 1)).2 ((DerivedArrowOver.cst j N).comp y j (n + 1))
      obtain ⟨c, rfl⟩ : ∃ c : EtaleHypercohomology _ (n + 1), (DerivedArrowOver.cst j N).act c (n + 1) = b := by
        by_cases h2 : n + 1 = 0
        · exact (gam_lc j N _ h2).2 b
        · have : ∀ b : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((cst Λ G).obj N)) (n + 1), b = 0 := fun b => by
            by_cases h3 : n + 1 < 0
            · exact gam_neg _ _ h3 b
            · exact (subsingleton_cohomology_const_Gm hl h N j hj (n + 1) (by omega)).elim _ _
          exact ⟨0, (this _).trans (this _).symm⟩
      exact ⟨c, (E1 _).1 ((r _ c).trans hb)⟩
    rw [DerivedArrowOver.gam_asc c R.a R.c (𝟙 A) 1, R.a_c, DerivedArrowOver.comp_zero]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂} {l k : ℕ}
theorem exists_geomPoint_factor_of_mem_range {j : X ⟶ Y} [IsOpenImmersion j] (z : GPt Y) (hz : z.pt ∈ Set.range j) :
    ∃ y : Sp z.Ω ⟶ X, y ≫ j = z.x := gam_lift j z.x fun p => by
  obtain rfl : p = IsLocalRing.closedPoint z.Ω := Subsingleton.elim _ _
  exact hz
theorem gam_van {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L} (h : φ.IsExt0) {T : Set Y}
    (hK : VanOn K (j ⁻¹' T)) : VanOn L T := fun x hx => by
  by_cases hj : x.pt ∈ Set.range j
  · obtain ⟨y, hy⟩ := exists_geomPoint_factor_of_mem_range x hj
    have h1 := hK ⟨x.Ω, y⟩ (by
      show (y ≫ j) _ ∈ T
      rw [hy]; exact hx)
    have : IsIso ((DerivedArrowOver.cartesianArrow y K).comp φ x.x 0 hy rfl).hom := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree y K) h.1 _ _
    exact ((shiftFunctor _ (0 : ℤ)).map_isZero h1).of_iso (asIso ((DerivedArrowOver.cartesianArrow y K).comp φ x.x 0 hy rfl).hom)
  · exact h.2 x hj
theorem gam_isSub {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L E : D Λ Y} {φ : DerivedArrowOver j 0 K L} (h : φ.IsExt0)
    {χ : DerivedArrowOver j 0 K E} (hχ : χ.IsCartesianOfDegree) {ι : DerivedArrowOver (𝟙 Y) 0 E L} (w : χ.comp ι j 0 = φ) : IsSub (Set.range j)ᶜ ι :=
  ⟨h.2, fun x hx => by
    obtain ⟨y, hy⟩ := exists_geomPoint_factor_of_mem_range x (not_not.1 hx)
    obtain ⟨α, e, hα⟩ := hχ.gam_fac y 0 (DerivedArrowOver.cartesianArrow x.x E)
    rw [← e, DerivedArrowOver.gam_asc α χ ι j 0, w]
    exact DerivedArrowOver.IsCartesianOfDegree.comp (hα (DerivedArrowOver.cart_isCartesianOfDegree _ _)) h.1 _ _⟩
theorem gam_bdd {j : X ⟶ Y} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L} (h : φ.IsExt0)
    (hK : Bdd K) : Bdd L := by
  obtain ⟨a, ha⟩ := hK
  obtain ⟨E, χ, hχ, H, -⟩ := exists_isExt0 j K
  obtain ⟨ι, w⟩ := (bijective_comp_of_isExt0 h hχ.1 0).2 φ
  have := H a ha
  exact ⟨a, (gam_isSub h hχ.1 w).isGE a⟩
theorem gam_b_bij {J K P L : D Λ X} (R : Tri J K P) (h : ∀ n (y : DerivedArrowOver (𝟙 X) n L J), y = 0) (n : ℤ) :
    Function.Bijective fun x : DerivedArrowOver (𝟙 X) n L P => x.comp R.b (𝟙 X) n := by
  refine ⟨(injective_iff_map_eq_zero (R.b.gam_R (𝟙 X) _ (𝟙 X) n n)).2 fun x hx => ?_,
    fun x => R.hom_pullback_exact_two (𝟙 X) n L x (h _ _)⟩
  obtain ⟨y, rfl⟩ := R.triangle_coexact_third (𝟙 X) (n - 1) n (by omega) L x hx
  rw [h _ y, DerivedArrowOver.zero_comp]
theorem gam_res_acyc {f : X ⟶ Y} {z : Y ⟶ X} [IsClosedImmersion z] (hz : z ≫ f = 𝟙 Y) {K P : D Λ X} {M : D Λ Y}
    {χ : DerivedArrowOver f 0 K M} (hχ : χ.IsCartesianOfDegree) {ρ : DerivedArrowOver (𝟙 X) 0 P K} (hρ : IsRes (Set.range z) ρ) : (ρ.comp χ f 0).Acyc := by
  obtain ⟨α, e, hα⟩ := hχ.gam_fac z 0 (DerivedArrowOver.id M)
  obtain ⟨φ, h1, -, h2⟩ := hρ.exists_push z (hα (DerivedArrowOver.id_isCartesianOfDegree M))
  refine DerivedArrowOver.Acyc.of_comp_left (α := φ) (ef := 𝟙 Y) (d := 0) hz (by simp) ?_ h1.acyc
  rw [DerivedArrowOver.comp_assoc_symm_of_eq φ ρ χ z 0, h2, e]
  exact (DerivedArrowOver.id_isCartesianOfDegree M).gam_acyc
theorem HH_eq_zero_of_acyc {J K P : D Λ X} (R : Tri J K P) (h : R.b.Acyc) (n : ℤ) (x : EtaleHypercohomology J n) : x = 0 := by
  have h1 : R.a.comp x (𝟙 X) n = 0 := (h n n (by simp)).1 (by
    simp only [DerivedArrowOver.act_id_map]
    rw [DerivedArrowOver.comp_assoc_symm_of_eq R.b R.a x (𝟙 X) 0, R.b_a]; simp)
  obtain ⟨y, rfl⟩ := R.ex₁ (n - 1) n (by omega) _ x h1
  obtain ⟨y', rfl⟩ := (h (n - 1) (n - 1) (by simp)).2 y
  simp only [DerivedArrowOver.act_id_map]
  rw [DerivedArrowOver.comp_assoc_symm_of_eq R.c R.b y' (𝟙 X) 1, R.c_b, DerivedArrowOver.zero_comp]
theorem gam_closed (t : Γ(X, ⊤)) : IsClosed (SectionZeroSet t) := (X.basicOpen t).isOpen.isClosed_compl
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [hΛ : Coef Λ l k] (hl : (l : Ω) ≠ 0) (Q : P1 (Sp Ω)) {M : D Λ (Sp Ω)}
  (hM : Bdd M) {K : D Λ Q.A} {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} (hχ : χ.IsCartesianOfDegree) {K' : D Λ Q.P} {eK : DerivedArrowOver Q.j 0 K K'}
  (hK : eK.IsExt0)
include hΛ hl hM hχ hK
theorem gam_K_zero {J : D Λ Q.P} {a : DerivedArrowOver (𝟙 _) 0 (done Λ Q.P) J} (ha : IsSub (Set.range Q.j')ᶜ a) (n : ℤ)
    (y : DerivedArrowOver (𝟙 _) n K' J) : y = 0 := by
  obtain ⟨i, i1, _, -, -, i2⟩ := Q.gam_inf
  obtain ⟨χE, -, hE⟩ := (DerivedArrowOver.cart_isCartesianOfDegree Q.p M).gam_fac Q.j 0 χ
  obtain ⟨ι, w⟩ := (bijective_comp_of_isExt0 hK (hE hχ) 0).2 eK
  have hι := gam_isSub hK (hE hχ) w
  have eT : SectionZeroSet Q.t' = Q.j' ⁻¹' (Set.range Q.j)ᶜ := Set.ext fun y => not_congr (Q.ov' y).symm
  obtain ⟨J₃, C, R, h1, h2, -⟩ := exists_res_tri (gam_closed Q.t') ((derivedEtalePullback Λ Q.j').obj ((derivedEtalePullback Λ Q.p).obj M))
  have hc : ((DerivedArrowOver.cartesianArrow Q.j' _).comp (DerivedArrowOver.cartesianArrow Q.p M) (Q.j' ≫ Q.p) 0).IsCartesianOfDegree :=
    DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  have hb : R.b.Acyc := DerivedArrowOver.Acyc.of_comp_right _ _ (gam_res_acyc i1 hc (i2 ▸ h2)) ((gam_acycMap hl Q.a1').acyc hc hM)
  obtain ⟨ψ, hψ, -⟩ := IsSub.lift (DerivedArrowOver.cartesianArrow Q.j' _) h1 hι (gam_closed _) eT.le
  have hψ' := IsSub.lift_isCartesianOfDegree (DerivedArrowOver.cartesianArrow Q.j' _) (eT ▸ h1) hι (DerivedArrowOver.cart_isCartesianOfDegree _ _) hψ
  have he := ha.isExt0 Q.j' (DerivedArrowOver.cst_isCartesianOfDegree (f := Q.j') (.of Λ Λ))
  apply (bijective_comp_of_isExt0 he hψ' n).1
  obtain ⟨b, hb', -⟩ := he.1.gam_fac (𝟙 _) n (ψ.comp y Q.j' n)
  simp only
  rw [← hb', HH_eq_zero_of_acyc R hb n b]; simp
theorem gam_core {ζ : Γ(Q.A, ⊤)} (hζ : Prim (l ^ k) ζ) {P : D Λ Q.A} {ρ : DerivedArrowOver (𝟙 Q.A) 0 P K} (hρ : IsRes (SectionZeroSet Q.t) ρ)
    {P' : D Λ Q.P} {eP : DerivedArrowOver Q.j 0 P P'} (hP : eP.IsExt0) (v : DerivedArrowOver (𝟙 Q.P) 2 K' P')
    (hv : eK.comp v Q.j 2 = (kummerGysinArrow (l ^ k) hζ Q.t hρ).comp eP Q.j 2) : v.Acyc := by
  obtain ⟨z, z1, _, -, -, z2⟩ : ∃ z : Sp Ω ⟶ Q.A, z ≫ Q.j ≫ Q.p = 𝟙 _ ∧ IsClosedImmersion z ∧
    IsClosedImmersion (z ≫ Q.j) ∧ Set.range (z ≫ Q.j) = (Set.range Q.j')ᶜ ∧ Set.range z = SectionZeroSet Q.t := Q.gam_swap.gam_inf
  have eT : SectionZeroSet Q.t = Q.j ⁻¹' (Set.range Q.j')ᶜ := Set.ext fun y => not_congr (Q.ov y).symm
  have hT : IsClosed (Set.range Q.j')ᶜ := Q.j'.isOpenEmbedding.isOpen_range.isClosed_compl
  obtain ⟨J₁, P₁, R₁, a1, b1, -⟩ := exists_res_tri (gam_closed Q.t) (done Λ Q.A)
  obtain ⟨J₂, P₂, R₂, a2, b2, -⟩ := exists_res_tri hT (done Λ Q.P)
  obtain ⟨ψ, hψ, -⟩ := IsRes.lift (DerivedArrowOver.u Q.j) b1 b2 (gam_closed _) eT.le
  have hψ' : ψ.IsExt0 := ⟨IsRes.lift_isCartesianOfDegree (DerivedArrowOver.u Q.j) (eT ▸ b1) b2 (DerivedArrowOver.cst_isCartesianOfDegree _) hψ,
    fun x hx => b2.1 x (not_not.2 ((Q.cov _).resolve_left hx))⟩
  intro n m hm
  have D1 := gam_b_bij R₁ (L := P) (fun _ y => y.eq_zero_of_van (gam_closed _) hρ.1 a1.1 (by simp)) n
  have hP' : VanOn P' (Set.range Q.j')ᶜᶜ := gam_van hP (by rw [Set.preimage_compl, ← eT]; exact hρ.1)
  have D2 := gam_b_bij R₂ (L := P') (fun _ y => y.eq_zero_of_van hT hP' a2.1 (by simp)) n
  have D3 := gam_b_bij R₂ (gam_K_zero hl Q hM hχ hK a2) m
  have c1 : Function.Bijective fun b : DerivedArrowOver (𝟙 _) n P P₁ => (kummerGysinArrow (l ^ k) hζ Q.t hρ).comp b (𝟙 _) m := by
    obtain rfl : m = n + 2 := by omega
    rw [← Function.Bijective.of_comp_iff _ ((Equiv.ofBijective _ D1).symm.bijective.comp
      (gam_res_acyc z1 hχ (z2 ▸ hρ) n n (by simp)))]
    convert (gam_B_iff hχ n n (n + 2) (by simp) rfl).2 (gamB_bet_of_bdd hl Q.a1 hζ R₁ b1 M hM n) using 1
    funext c
    refine bet_naturality hζ (χ.act c n) _ ?_ hζ (gam_fn_id _).symm (gam_fn_id _).symm hρ b1
    exact ((Equiv.ofBijective _ D1).apply_symm_apply _).trans (DerivedArrowOver.gam_act_l ρ χ c n)
  have c2 : Function.Bijective fun y : DerivedArrowOver Q.j n P P₂ => (kummerGysinArrow (l ^ k) hζ Q.t hρ).comp y Q.j m := by
    rw [← Function.Bijective.of_comp_iff _ (hψ'.1.bij (𝟙 _) Q.j (by simp) n n (by simp) P)]
    convert (hψ'.1.bij (𝟙 _) Q.j (by simp) m m (by simp) K).comp c1 using 1
    funext b
    exact DerivedArrowOver.comp_assoc_symm_of_eq _ b ψ (𝟙 _) m
  have c3 : Function.Bijective fun x : DerivedArrowOver (𝟙 _) n P' P₂ => v.comp x (𝟙 _) m := by
    rw [← (bijective_comp_of_isExt0 hψ' hK.1 m).of_comp_iff']
    convert c2.comp (bijective_comp_of_isExt0 hψ' hP.1 n) using 1
    funext x
    simp only [Function.comp]
    rw [DerivedArrowOver.comp_assoc_symm_of_eq eK v x Q.j 2, hv, DerivedArrowOver.gam_asc _ eP x Q.j n]
  rw [← Function.Bijective.of_comp_iff _ D2]
  convert D3.comp c3 using 1
  funext x
  simp only [Function.comp, DerivedArrowOver.act_id_map]
  exact DerivedArrowOver.comp_assoc_symm_of_eq v x R₂.b (𝟙 _) m
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y S S' : SmallScheme₂} {l k : ℕ}
theorem P1.exists_projLine_isPullback (Q : P1 S) (g : S' ⟶ S) : ∃ (Q₁ : P1 S') (G : Q₁.P ⟶ Q.P) (a : Q₁.A ⟶ Q.A),
    IsPullback G Q₁.p Q.p g ∧ IsPullback a Q₁.j Q.j G ∧ fn a Q.t = Q₁.t := by
  obtain ⟨Q₁, e, a, -, h1, h2, -, h3, -⟩ := Q.bc (IsPullback.of_hasPullback Q.p g)
  exact ⟨Q₁, _, a, IsPullback.of_iso_pullback ⟨by rw [← h1]; simp [pullback.condition]⟩ (eqToIso e) rfl h1, h2, h3⟩
theorem exists_isExt0_comp_cart {X' Y' : SmallScheme₂} {j : X ⟶ Y} {j₁ : X' ⟶ Y'} {a : X' ⟶ X} {G : Y' ⟶ Y} (sq : IsPullback a j₁ j G)
    {B : D Λ X} {B' : D Λ Y} {e : DerivedArrowOver j 0 B B'} (he : e.IsExt0) :
    ∃ e₁ : DerivedArrowOver j₁ 0 ((derivedEtalePullback Λ a).obj B) ((derivedEtalePullback Λ G).obj B'), e₁.IsExt0 ∧
      e₁.comp (DerivedArrowOver.cartesianArrow G B') (a ≫ j) 0 sq.w.symm = (DerivedArrowOver.cartesianArrow a B).comp e (a ≫ j) 0 := by
  obtain ⟨e₁, h1, h2⟩ := (DerivedArrowOver.cart_isCartesianOfDegree G B').gam_fac j₁ 0 ((DerivedArrowOver.cartesianArrow a B).comp e (a ≫ j) 0) sq.w.symm
  refine ⟨e₁, ⟨h2 (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) he.1 _ _), fun x hx =>
    VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree G B') he.2 x fun ⟨y, hy⟩ => hx ?_⟩, h1⟩
  obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback sq y x.pt hy
  exact ⟨z, hz⟩
variable [hΛ : Coef Λ l k]
include hΛ
theorem gam_core' {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hl : (l : Ω) ≠ 0) (Q : P1 (Sp Ω)) (s : Γ(Sp Ω, ⊤))
    {M : D Λ (Sp Ω)} (hM : Bdd M) {K : D Λ Q.A} {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} (hχ : χ.IsCartesianOfDegree) {K' : D Λ Q.P}
    {eK : DerivedArrowOver Q.j 0 K K'} (hK : eK.IsExt0) {ζ : Γ(Q.A, ⊤)} (hζ : Prim (l ^ k) ζ) {P : D Λ Q.A} {ρ : DerivedArrowOver (𝟙 Q.A) 0 P K}
    (hρ : IsRes (SectionZeroSet (Q.t - fn (Q.j ≫ Q.p) s)) ρ) {P' : D Λ Q.P} {eP : DerivedArrowOver Q.j 0 P P'} (hP : eP.IsExt0)
    (v : DerivedArrowOver (𝟙 Q.P) 2 K' P') (hv : eK.comp v Q.j 2 = (kummerGysinArrow (l ^ k) hζ _ hρ).comp eP Q.j 2) : v.Acyc := by
  obtain ⟨j₂, _, h1, h2, h3, h4, h5, h6⟩ := Q.gam_transl s
  exact gam_core hl ⟨Q.P, Q.p, Q.A, Q.j, _, Q.A', j₂, Q.t', h1, h2, h3, h4, h5, h6⟩ hM hχ hK hζ hρ hP v hv
theorem gam_point [IsQuasiCompactSeparated S] (Q : P1 S) {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) (s : Γ(S, ⊤)) {M : D Λ S} (hM : Bdd M)
    {K P : D Λ Q.A} {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} (hχ : χ.IsCartesianOfDegree) {ρ : DerivedArrowOver (𝟙 Q.A) 0 P K}
    (hρ : IsRes (SectionZeroSet (Q.t - fn (Q.j ≫ Q.p) s)) ρ) (x : ShriekPushforward Q K) (y : ShriekPushforward Q P) (w : DerivedArrowOver (𝟙 S) 2 x.L y.L)
    (hw : x.Map y (kummerGysinArrow (l ^ k) (hζ.fn (Q.j ≫ Q.p)) _ hρ) w) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (g : Sp Ω ⟶ S) : ((DerivedArrowOver.cartesianArrow g x.L).comp w (g ≫ 𝟙 S) 2).IsCartesianOfDegree := by
  obtain ⟨v, hv, hw⟩ := hw
  have hl : (l : Ω) ≠ 0 :=
    (gam_prim_unit hΛ.pr hΛ.pos ((hζ.fn g).map (Scheme.ΓSpecIso (.of Ω)).hom.hom)).ne_zero
  have hS : Inv (l ^ k) S := by
    have := (gam_prim_unit hΛ.pr hΛ.pos hζ).pow k
    rwa [← Nat.cast_pow] at this
  have bc : BCAlong Λ Q.p g := (properBaseChange_projLine hS Q).baseChangeAlong_of_properBaseChange g
  obtain ⟨Q₁, G, a, sqP, sqA, ht⟩ := Q.exists_projLine_isPullback g
  have hj := sqA.w.symm
  have hp := sqP.w.symm
  have hf : (Q₁.j ≫ Q₁.p) ≫ g = a ≫ Q.j ≫ Q.p := by rw [Category.assoc, hp, reassoc_of% hj]
  have bK : Bdd K := hχ.bdd hM
  have bP : Bdd P := by obtain ⟨n, _⟩ := bK; exact ⟨n, hρ.isGE n⟩
  obtain ⟨eK, hK, wK⟩ := exists_isExt0_comp_cart sqA x.he
  obtain ⟨eP, hP, wP⟩ := exists_isExt0_comp_cart sqA y.he
  obtain ⟨φK, BK⟩ := exists_isBC sqP x.φ _ _ (DerivedArrowOver.cart_isCartesianOfDegree G _) (DerivedArrowOver.cart_isCartesianOfDegree g _)
  obtain ⟨φP, BP⟩ := exists_isBC sqP y.φ _ _ (DerivedArrowOver.cart_isCartesianOfDegree G _) (DerivedArrowOver.cart_isCartesianOfDegree g _)
  have pK := bc _ _ _ _ BK (gam_bdd x.he bK) x.hφ
  have pP := bc _ _ _ _ BP (gam_bdd y.he bP) y.hφ
  obtain ⟨χ₁, -, hχ₁⟩ := (DerivedArrowOver.cart_isCartesianOfDegree g M).gam_fac (Q₁.j ≫ Q₁.p) 0 ((DerivedArrowOver.cartesianArrow a K).comp χ (a ≫ Q.j ≫ Q.p) 0) hf
  obtain ⟨ρ₁, wρ, -⟩ := (DerivedArrowOver.cart_isCartesianOfDegree a K).gam_fac (𝟙 _) 0 ((DerivedArrowOver.cartesianArrow a P).comp ρ a 0)
  obtain ⟨v₁, wv, -⟩ := (DerivedArrowOver.cart_isCartesianOfDegree G y.B').gam_fac (𝟙 _) 2 ((DerivedArrowOver.cartesianArrow G x.B').comp v G 2)
  obtain ⟨w₁, ww, -⟩ := (DerivedArrowOver.cart_isCartesianOfDegree g y.L).gam_fac (𝟙 _) 2 ((DerivedArrowOver.cartesianArrow g x.L).comp w (g ≫ 𝟙 S) 2)
  have et : Q₁.t - fn (Q₁.j ≫ Q₁.p) (fn g s) = fn a (Q.t - fn (Q.j ≫ Q.p) s) := by
    rw [← gam_fn_comp, hf, gam_fn_comp a, ← ht]; simp only [fn, map_sub]
  have hρ₁ : IsRes (SectionZeroSet (Q₁.t - fn (Q₁.j ≫ Q₁.p) (fn g s))) ρ₁ := by
    have := IsRes.isRes_preimage_of_isCartesianOfDegree (DerivedArrowOver.cartesianArrow a K) hρ (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree a P) wρ.symm
    rwa [et, show SectionZeroSet (fn a (Q.t - fn (Q.j ≫ Q.p) s)) = a ⁻¹' SectionZeroSet (Q.t - fn (Q.j ≫ Q.p) s) from
      Set.ext fun y => not_congr (gam_mem a _ y).symm]
  have hζ₁ := (hζ.fn (Q.j ≫ Q.p)).fn a
  have nb := bet_naturality (hζ.fn (Q.j ≫ Q.p)) (DerivedArrowOver.cartesianArrow a K) (DerivedArrowOver.cartesianArrow a P) wρ.symm hζ₁ rfl et hρ₁ hρ
  have av : v₁.Acyc := gam_core' hl Q₁ (fn g s) ((DerivedArrowOver.cart_isCartesianOfDegree g M).bdd hM)
    (hχ₁ (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hχ _ _)) hK hζ₁ hρ₁ hP v₁ (by
      refine (DerivedArrowOver.cart_isCartesianOfDegree G y.B').gam_inj (a ≫ Q.j) 2 hj rfl ?_
      rw [DerivedArrowOver.gam_asc eK v₁ _ G 2, wv, DerivedArrowOver.comp_assoc_symm_of_eq eK _ v (a ≫ Q.j) 0, wK, DerivedArrowOver.gam_asc _ x.e v Q.j 2, hv,
        DerivedArrowOver.gam_asc _ eP _ (a ≫ Q.j) 0, wP, DerivedArrowOver.comp_assoc_symm_of_eq _ _ y.e a 2, DerivedArrowOver.comp_assoc_symm_of_eq _ (DerivedArrowOver.cartesianArrow a P) y.e a 2]
      exact congrArg (DerivedArrowOver.comp · y.e (a ≫ Q.j) 2) nb.symm)
  have e : φK.comp w₁ Q₁.p 2 = v₁.comp φP Q₁.p 2 := by
    refine (DerivedArrowOver.cart_isCartesianOfDegree g y.L).gam_inj (G ≫ Q.p) 2 hp rfl ?_
    rw [DerivedArrowOver.gam_asc φK w₁ _ (g ≫ 𝟙 S) 2, ww, DerivedArrowOver.comp_assoc_symm_of_eq φK _ w (G ≫ Q.p) 0, BK.w, DerivedArrowOver.gam_asc _ x.φ w Q.p 2, hw,
      DerivedArrowOver.gam_asc v₁ φP _ (G ≫ Q.p) 0, BP.w, DerivedArrowOver.comp_assoc_symm_of_eq v₁ _ y.φ G 2, wv, DerivedArrowOver.gam_asc _ v y.φ Q.p 2]
  have aw : w₁.Acyc := DerivedArrowOver.Acyc.of_comp_left (α := φK) (ef := Q₁.p) (d := 2) (by simp) rfl
    (by rw [e]; exact av.comp pP.acyc _ _) pK.acyc
  rw [← ww]
  exact DerivedArrowOver.IsCartesianOfDegree.comp ((DerivedArrowOver.isCartesianOfDegree_iff_acyc w₁).2 aw) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
theorem gamma_isCartesianOfDegree [IsQuasiCompactSeparated S] (Q : P1 S) {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) (s : Γ(S, ⊤)) {M : D Λ S} (hM : Bdd M)
    {K P : D Λ Q.A} {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} (hχ : χ.IsCartesianOfDegree) {ρ : DerivedArrowOver (𝟙 Q.A) 0 P K}
    (hρ : IsRes (SectionZeroSet (Q.t - fn (Q.j ≫ Q.p) s)) ρ) (x : ShriekPushforward Q K) (y : ShriekPushforward Q P) (w : DerivedArrowOver (𝟙 S) 2 x.L y.L)
    (hw : x.Map y (kummerGysinArrow (l ^ k) (hζ.fn (Q.j ≫ Q.p)) _ hρ) w) : w.IsCartesianOfDegree :=
  w.isCartesianOfDegree_of_small fun pt _ => gam_point Q hζ s hM hχ hρ x y w hw pt.x
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {S : SmallScheme₂}

structure cpt_Gam (n : ℕ) [Tor Λ n] (Q : P1 S) {ζ : Γ(S, ⊤)} (hζ : Prim n ζ) {M : D Λ S} {K : D Λ Q.A}
    (χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M) {B' : D Λ Q.P} (e : DerivedArrowOver Q.j 0 K B') where
  σ : S ⟶ Q.A
  hσ : σ ≫ Q.j ≫ Q.p = 𝟙 S
  ht : fn σ Q.t = 0
  P : D Λ Q.A
  ρ : DerivedArrowOver (𝟙 Q.A) 0 P K
  hρ : IsRes (SectionZeroSet (Q.t - fn (Q.j ≫ Q.p) 0)) ρ
  hρ' : IsRes (Set.range σ) ρ
  α : DerivedArrowOver σ 0 M K
  hα : α.comp χ (𝟙 S) 0 hσ = DerivedArrowOver.id M
  hαc : α.IsCartesianOfDegree
  φσ : DerivedArrowOver σ 0 M P
  hφσ : φσ.IsPush
  hφσc : φσ.IsCartesianOfDegree
  wσ : φσ.comp ρ σ 0 = α
  P' : D Λ Q.P
  eP : DerivedArrowOver Q.j 0 P P'
  heP : eP.IsExt0
  hθ : (φσ.comp eP (σ ≫ Q.j) 0).IsPush
  ψ : DerivedArrowOver Q.p 0 P' M
  hψ : ψ.IsPush
  wψ : (φσ.comp eP (σ ≫ Q.j) 0).comp ψ (𝟙 S) 0 (by rw [Category.assoc, hσ]) = DerivedArrowOver.id M
  L : D Λ S
  φ : DerivedArrowOver Q.p 0 B' L
  hφ : φ.IsPush
  v : DerivedArrowOver (𝟙 Q.P) 2 B' P'
  wv : e.comp v Q.j 2 = (kummerGysinArrow n (hζ.fn (Q.j ≫ Q.p)) _ hρ).comp eP Q.j 2
  w : DerivedArrowOver (𝟙 S) 2 L M
  ww : φ.comp w Q.p 2 = v.comp ψ Q.p 2
  hw : w.IsCartesianOfDegree

section
variable {l k : ℕ} [hΛ : Coef Λ l k]
include hΛ

theorem cpt_gam_exists [IsQuasiCompactSeparated S] (Q : P1 S) {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) {M : D Λ S} (hM : Bdd M)
    {K : D Λ Q.A} {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} (hχ : χ.IsCartesianOfDegree) {B' : D Λ Q.P} {e : DerivedArrowOver Q.j 0 K B'}
    (he : e.IsExt0) : Nonempty (cpt_Gam (l ^ k) Q hζ χ e) := by
  obtain ⟨σ, hσ, ht⟩ := cpt_section Q.a1 (fun _ => (0 : Γ(S, ⊤)))
  have ht' : fn σ Q.t = 0 := ht ()
  have hσ' : σ ≫ Q.j ≫ Q.p = 𝟙 S := hσ
  have hzr : SectionZeroSet (Q.t - fn (Q.j ≫ Q.p) 0) = Set.range σ := by
    rw [cpt_sectionZeroSet]; exact zer_sub_fn_eq_range Q.a1 σ hσ (fun _ => 0) ht
  have : IsClosedImmersion (σ ≫ Q.j ≫ Q.p) := by rw [hσ']; infer_instance
  have hci : IsClosedImmersion σ := IsClosedImmersion.of_comp σ (Q.j ≫ Q.p)
  have : IsClosedImmersion ((σ ≫ Q.j) ≫ Q.p) := by rw [Category.assoc, hσ']; infer_instance
  have hci' : IsClosedImmersion (σ ≫ Q.j) := IsClosedImmersion.of_comp (σ ≫ Q.j) Q.p
  obtain ⟨a, ha⟩ := hM
  obtain ⟨α, hα⟩ := (hχ.bij σ (𝟙 S) hσ' 0 0 (by omega) M).2 (DerivedArrowOver.id M)
  have hαc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hα ▸ DerivedArrowOver.id_isCartesianOfDegree M) hχ
  obtain ⟨P, φσ, -, hφσ⟩ := DerivedArrowOver.exists_push σ M a
  have hφσc : φσ.IsCartesianOfDegree := hφσ.isCartesianOfDegree_closed
  obtain ⟨ρ, wσ⟩ := (hφσ.bij (𝟙 Q.A) σ (Category.comp_id _) 0 0 (by omega) K).2 α
  have hρ' : IsRes (Set.range σ) ρ := isRes_of_push hαc hφσ wσ
  have hρ : IsRes (SectionZeroSet (Q.t - fn (Q.j ≫ Q.p) 0)) ρ := by rw [hzr]; exact hρ'
  obtain ⟨P', eP, heP, -, -⟩ := exists_isExt0 Q.j P
  have hθc : (φσ.comp eP (σ ≫ Q.j) 0).IsCartesianOfDegree := hφσc.comp heP.1 _ _
  have hvan : VanOn P' (Set.range (σ ≫ Q.j))ᶜ := by
    refine cpt_vanOn_mono (vanOn_image_union_compl_of_isExt0 heP hρ'.1) ?_
    intro z hz
    by_cases hj : z ∈ Set.range Q.j
    · obtain ⟨y, rfl⟩ := hj
      left; exact ⟨y, fun ⟨s, hs⟩ => hz ⟨s, by rw [Scheme.Hom.comp_apply, hs]⟩, rfl⟩
    · right; exact hj
  have hθ : (φσ.comp eP (σ ≫ Q.j) 0).IsPush := DerivedArrowOver.IsCartesianOfDegree.isPush_closed hθc hvan
  obtain ⟨ψ, wψ⟩ := (hθ.bij Q.p (𝟙 S) (by rw [Category.assoc, hσ']) 0 0 (by omega) M).2 (DerivedArrowOver.id M)
  have hψ : ψ.IsPush := DerivedArrowOver.IsPush.of_comp _ _ (wψ ▸ cpt_id_isPush M) hθ
  have hKb : Bdd K := DerivedArrowOver.IsCartesianOfDegree.bdd hχ ⟨a, ha⟩
  obtain ⟨a', ha'⟩ := bdd_of_isExt0_of_bdd he hKb
  obtain ⟨L, φ, -, hφ⟩ := DerivedArrowOver.exists_push Q.p B' a'
  obtain ⟨v, wv, -⟩ := DerivedArrowOver.IsExt0.bij heP (IsPullback.of_id_snd (f := Q.j)) e he.1 2
    (kummerGysinArrow (l ^ k) (hζ.fn (Q.j ≫ Q.p)) _ hρ)
  have wv' : e.comp v Q.j 2 = (kummerGysinArrow (l ^ k) (hζ.fn (Q.j ≫ Q.p)) _ hρ).comp eP Q.j 2 :=
    cpt_comp_fg (Category.comp_id _) _ _ wv
  obtain ⟨w, ww⟩ := (hφ.bij (𝟙 S) Q.p (Category.comp_id _) 2 2 (by omega) M).2 (v.comp ψ Q.p 2)
  let x : ShriekPushforward Q K := ⟨B', e, he, L, φ, hφ⟩
  let y : ShriekPushforward Q P := ⟨P', eP, heP, M, ψ, hψ⟩
  have hw : w.IsCartesianOfDegree := gamma_isCartesianOfDegree Q hζ 0 ⟨a, ha⟩ hχ hρ x y w ⟨v, wv', ww⟩
  exact ⟨⟨σ, hσ', ht', P, ρ, hρ, hρ', α, hα, hαc, φσ, hφσ, hφσc, wσ, P', eP, heP, hθ, ψ, hψ, wψ, L, φ, hφ,
    v, wv', w, ww, hw⟩⟩

end
end EtaleCohomologyTheory
end
end
