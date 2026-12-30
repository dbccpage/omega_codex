import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexCone
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.BlockPoles
open CategoryTheory Limits Sh
variable {R ι : Type} [CommRing R] {I : Type 1}

section
variable {M M' A : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, AddCommGroup (M' i)] [∀ i, Module R (M' i)]

variable (R M) in
structure Born where
  P : ∀ {A : I → Type}, (∀ i, A i → M i) → Prop
  zero : ∀ {A}, P (A := A) fun _ _ => 0
  add : ∀ {A x y}, P (A := A) x → P y → P fun i t => x i t + y i t
  span : ∀ {A A' x y}, P (A := A) x → (∀ i t, y i t ∈ Submodule.span R (.range (x i))) → P (A := A') y

namespace Born
variable {B : Born R M} {x y : ∀ i, A i → M i}
theorem P.of (h : B.P x) (e : ∀ i t, x i t = y i t) : B.P y := funext₂ e ▸ h
theorem P.smul (h : B.P x) (r : R) : B.P fun i t => r • x i t := B.span h fun _ t => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
theorem P.sign (h : B.P x) (r : ℤˣ) : B.P fun i t => r • x i t := (h.smul (r : ℤ)).of fun _ _ => Int.cast_smul_eq_zsmul ..
theorem P.add (h : B.P x) (k : B.P y) : B.P fun i t => x i t + y i t := B.add h k
theorem P.sub (h : B.P x) (k : B.P y) : B.P fun i t => x i t - y i t := (h.add (k.smul (-1))).of fun _ _ => by module

def comap (B : Born R M) (f : ∀ i, M' i →ₗ[R] M i) : Born R M' where
  P x := B.P fun i t => f i (x i t)
  zero := B.zero.of (by simp)
  add h k := (h.add k).of (by simp)
  span h m := B.span h fun i t => by rw [Set.range_comp' (f i), Submodule.span_image]; exact ⟨_, m i t, rfl⟩

def all {J : Sort*} (B : J → Born R M) : Born R M := ⟨fun x => ∀ j, (B j).P x, fun j => (B j).zero, fun h k j => (h j).add (k j), fun h m j => (B j).span (h j) m⟩

def Maps (B : Born R M) (B' : Born R M') (f : ∀ i, M i → M' i) : Prop := ∀ ⦃A x⦄, B.P (A := A) x → B'.P fun i t => f i (x i t)
end Born
end

theorem comm_apply {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} (f : Y ⟶ Y') (a b x) : (Y'.d a b).hom ((f.f a).hom x) = (f.f b).hom ((Y.d a b).hom x) := congr($(f.comm a b).hom x)
theorem d_d_apply_eq_zero₂ (Y : ArtinAllFields.OperatorCalculus.Cx R) (a b c x) : (Y.d b c).hom ((Y.d a b).hom x) = 0 := congr($(Y.d_comp_d a b c).hom x)

variable (𝓛 : Filter I) (top : ℤ) {Y Y' : I → ArtinAllFields.OperatorCalculus.Cx R} (U : ι → ∀ i, Y i ⟶ Y i) (z : ∀ i, Y i ⟶ Y i) (B : ∀ a, Born R fun i => (Y i).X a) {u : R}

structure IsBoundedChainControl : Prop where
  d : ∀ a b, a + 1 = b → (B a).Maps (B b) fun i => ((Y i).d a b).hom
  op : ∀ k a, (B a).Maps (B a) fun i => ((U k i).f a).hom
  kill : ∀ {a A x}, (B a).P (A := A) x → ∀ᶠ i in 𝓛, ∀ t, ((z i).f a).hom (x i t) = 0
  proj : ∀ i a, Projective ((Y i).X a)
  top : ∀ i, ∀ a > top, IsZero ((Y i).X a)

def Fills (f : ∀ i a, (Y i).X a → (Y i).X a) : Prop := ∀ (a) {A : I → Type} (x : ∀ i, A i → (Y i).X (a + 1)),
  ((B (a + 1 + 1)).P fun i t => ((Y i).d _ _).hom (x i t)) → ∃ y : ∀ i, A i → (Y i).X a, (B (a + 1)).P fun i t => f i _ (x i t) - ((Y i).d _ _).hom (y i t)

variable {𝓛 top U z B}

theorem IsBoundedChainControl.null (h : IsBoundedChainControl 𝓛 top U z B) (fl : Fills B fun _ _ => (u • ·)) (j) : ∀ᶠ i in 𝓛, ∃ α β,
    u ^ (top + 1 - j).toNat • (z i).f j = α ≫ (Y i).d (j - 1) j + (Y i).d j (j + 1) ≫ β := by
  have key (m : ℕ) : ∀ a j, a + 1 = j → top < j + m → ∃ (α : ∀ i, (Y i).X j →ₗ[R] (Y i).X a) (β : ∀ i, (Y i).X (j + 1) →ₗ[R] (Y i).X j),
      (B j).P fun i x => (u ^ m • .id - β i ∘ₗ ((Y i).d j _).hom - ((Y i).d a j).hom ∘ₗ α i : Module.End R ((Y i).X j)) x := by
    induction m with
    | zero => exact fun a j _ l => ⟨0, 0, (B j).zero.of fun i _ => (ModuleCat.subsingleton_of_isZero (h.top i j (by omega))).elim _ _⟩
    | succ m ih =>
      rintro a _ rfl l
      obtain ⟨β, γ, bd⟩ := ih (a + 1) _ rfl (by omega)
      let e (i) : Module.End R ((Y i).X (a + 1)) := u ^ m • .id - β i ∘ₗ ((Y i).d _ _).hom
      obtain ⟨y, hy⟩ := fl a (fun i => e i) ((B _).span bd fun i x => Submodule.subset_span ⟨((Y i).d _ _).hom x, by simp [e, d_d_apply_eq_zero₂]⟩)
      have := h.proj
      choose s hs using fun i => Module.projective_def.1 (inferInstance : Module.Projective R ((Y i).X (a + 1)))
      refine ⟨fun i => Finsupp.linearCombination R (y i) ∘ₗ s i, fun i => u • β i, (B _).span hy fun i x => Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨s i x, ?_⟩⟩
      have := congrArg (u • e i) (hs i x)
      simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_smul, id] at this
      simp only [LinearMap.smul_apply] at this
      simp only [smul_sub, Finsupp.sum_sub, this]
      simp [e, Finsupp.linearCombination_apply, map_finsuppSum, pow_succ', mul_smul, smul_sub]
  obtain ⟨α, β, bd⟩ := key (top + 1 - j).toNat (j - 1) j (by omega) (by omega)
  refine (h.kill bd).mono fun i e => ⟨ModuleCat.ofHom (α i) ≫ (z i).f _, ModuleCat.ofHom (β i) ≫ (z i).f _, ?_⟩
  ext x; simpa [comm_apply, sub_eq_iff_eq_add] using e x

theorem IsBoundedChainControl.cone (h : IsBoundedChainControl 𝓛 top U z B) (fl : Fills B fun _ _ => (u • ·)) {k} (c : ∀ i, AsCone (U k i) (Y' i)) {U' : ι → ∀ i, Y' i ⟶ Y' i} {z' : ∀ i, Y' i ⟶ Y' i}
    (hU : ∀ l i, (c i).Hom (c i) (U l i) (U l i) (U' l i)) (hz : ∀ i, (c i).Hom (c i) (z i) (z i) (z' i)) :
    ∃ B', IsBoundedChainControl 𝓛 top U' z' B' ∧ Fills B' fun _ _ => (u ^ 2 • ·) := by
  choose p q h₁ h₂ h₃ h₄ h₅ using fun i a => (c i).split a _ rfl
  have dl (i a) := eq_sub_of_add_eq' ((c i).d a _ _ rfl rfl).symm
  have pd (i a) : (Y' i).d a (a + 1) ≫ p i _ = -p i a ≫ (Y i).d _ _ :=
    (c i).ext_X (by simp [reassoc_of% dl, h₁, h₄, reassoc_of% h₁]) (by simp [h₄, reassoc_of% h₄])
  have qd (i a) : (Y' i).d a (a + 1) ≫ q i _ = p i a ≫ (U k i).f _ + q i a ≫ (Y i).d _ _ :=
    (c i).ext_X (by simp [reassoc_of% dl, h₂, h₃, reassoc_of% h₁, reassoc_of% h₃]) (by simp [h₂, reassoc_of% h₄, reassoc_of% h₂])
  have hom {i f g} (H : (c i).Hom (c i) f f g) (a) : g.f a = p i a ≫ f.f _ ≫ (c i).inl _ _ + q i a ≫ f.f _ ≫ (c i).inr.f _ :=
    (c i).ext_X (by simp [H.2 a _ rfl, reassoc_of% h₁, reassoc_of% h₃]) (by simpa [reassoc_of% h₄, reassoc_of% h₂] using congr($(H.1).f a))
  have := h.proj
  have pr (i a) : Projective ((Y' i).X a) := ⟨fun f e _ => ⟨p i a ≫ Projective.factorThru ((c i).inl _ _ ≫ f) e + q i a ≫ Projective.factorThru ((c i).inr.f _ ≫ f) e,
    by simpa using h₅ i a =≫ f⟩⟩
  simp only [ModuleCat.hom_ext_iff, LinearMap.ext_iff, ModuleCat.hom_comp, LinearMap.comp_apply] at h₁ h₂ h₃ h₄ pd qd
  refine ⟨fun a => .all (cond · ((B _).comap fun i => (p i a).hom) ((B _).comap fun i => (q i a).hom)), ⟨?_, fun l a A x b => ?_, fun b => ?_, pr,
    fun i a l => (IsZero.iff_id_eq_zero _).2 ((c i).ext_X ((h.top i _ (by omega)).eq_of_src _ _) ((h.top i _ l).eq_of_src _ _))⟩, fun a A x b => ?_⟩
  · rintro a _ rfl A x b
    exact Bool.rec (((h.op k _ (b true)).add (h.d _ _ rfl (b false))).of (by simp [qd])) (((h.d _ _ rfl (b true)).smul (-1)).of (by simp [pd]))
  · exact Bool.rec ((h.op l _ (b false)).of (by simp [hom (hU l _), h₂, h₃])) ((h.op l _ (b true)).of (by simp [hom (hU l _), h₁, h₄]))
  · filter_upwards [h.kill (b true), h.kill (b false)] with i e e' t
    simp [hom (hz i), e, e']
  have b₁ : (B _).P _ := b true
  have b₂ : (B _).P _ := b false
  obtain ⟨y₁, e₁⟩ := fl _ (fun i t => (p i _).hom (x i t)) ((b₁.smul (-1)).of (by simp [pd]))
  obtain ⟨y₂, e₂⟩ := fl a (fun i t => u • (q i _).hom (x i t) + ((U k i).f _).hom (y₁ i t)) (((b₂.smul u).sub (h.op k _ e₁)).of (by simp [qd, comm_apply]))
  refine ⟨fun i t => ((c i).inr.f _).hom (y₂ i t) - u • ((c i).inl _ _).hom (y₁ i t), Bool.rec (e₂.of fun i t => ?_) ((e₁.smul u).of fun i t => ?_)⟩ <;>
    simp [pd, qd, h₁, h₂, h₃, h₄] <;> module

section
variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] (Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R) [Φ.Additive] (π : CochainComplex 𝒞 ℤ) {a b n a' b' n' : ℤ}

variable (a b n) in
def pr : ((tot Φ).obj π).X n ⟶ (Φ.obj (π.X a)).X b := totDesc Φ n fun a' b' => if h : a' = a ∧ b' = b then eqToHom (by rw [h.1, h.2]) else 0

theorem proj_totOf (h : a + b = n) (x) : (pr Φ π a b n).hom ((totOf Φ π a b n).hom x) = x := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, pr, totOf_desc h]; simp

theorem proj_totOf_of_ne (h : a' + b' = n) (ne : a' ≠ a) (x) : (pr Φ π a b n).hom ((totOf Φ π a' b' n).hom x) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, pr, totOf_desc h]; simp [ne]

theorem d_of (h : a + b = n) (ha : a + 1 = a') (hb : b + 1 = b') (x) : (((tot Φ).obj π).d n (n + 1)).hom ((totOf Φ π a b n).hom x) =
    (totOf Φ π a' b _).hom (((Φ.map (π.d a a')).f b).hom x) + a.negOnePow • (totOf Φ π a b' _).hom (((Φ.obj _).d b b').hom x) :=
  congr($(totOf_d (Φ := Φ) (V := π) h ha hb rfl).hom x)

theorem map_of (T : Φ ⟶ Φ) (x) : (((totMap T).app π).f n).hom ((totOf Φ π a b n).hom x) = (totOf Φ π a b n).hom (((T.app _).f b).hom x) :=
  congr($(totOf_totMap (V := π) (a := a) (b := b) (n := n) T).hom x)

theorem proj_total_d (h : a' + b = n) (ha : a + 1 = a') (hb : b + 1 = b') (x) : (pr Φ π a' b' _).hom ((((tot Φ).obj π).d n (n + 1)).hom x) =
    ((Φ.map (π.d a a')).f b').hom ((pr Φ π a b' n).hom x) + a'.negOnePow • ((Φ.obj _).d b b').hom ((pr Φ π a' b n).hom x) := by
  subst ha hb
  refine tot_induction x (fun c e s y => ?_) fun _ _ h k => by simp only [map_add, h, k, smul_add]; abel
  rw [d_of Φ π s rfl rfl]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | _ : c = a ∧ e = b + 1 ∨ c = a + 1 ∧ e = b ∨ c ≠ a ∧ c ≠ a + 1 := by omega
  all_goals simp (disch := omega) only [map_add, map_zsmul_unit, proj_totOf, proj_totOf_of_ne, map_zero, smul_zero]

theorem proj_totMap (h : a + b = n) (T : Φ ⟶ Φ) (x) : (pr Φ π a b n).hom ((((totMap T).app π).f n).hom x) = ((T.app _).f b).hom ((pr Φ π a b n).hom x) := by
  refine tot_induction x (fun c e s y => ?_) fun _ _ h k => by simp only [map_add, h, k]
  obtain ⟨rfl, rfl⟩ | _ : c = a ∧ e = b ∨ c ≠ a := by omega
  all_goals simp (disch := omega) only [map_of, proj_totOf, proj_totOf_of_ne, map_zero]

theorem sum_totOf_proj {w : ℕ} (h : Within w π) (x) : ∑ a ∈ Finset.Icc (-w : ℤ) w, (totOf Φ π a (n - a) n).hom ((pr Φ π _ _ n).hom x) = x := by
  refine tot_induction x (fun c e s y => ?_) fun _ _ h k => by simp only [map_add, Finset.sum_add_distrib, h, k]
  obtain rfl : e = n - c := by omega
  rw [Finset.sum_eq_single c (fun a _ ne => by rw [proj_totOf_of_ne Φ π s ne.symm, map_zero]) fun m => ?_, proj_totOf Φ π s]
  simp [(ModuleCat.subsingleton_of_isZero (Tot.isZero_obj (Φ := Φ) (h c (by simp at m; omega)))).elim y 0]

theorem exists_isBoundedChainControl_total [Linear R 𝒞] (Φ : I → 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R) [∀ i, (Φ i).Additive] [∀ i, (Φ i).Linear R] {w : ℕ} (wi : Within w π) (U : ι → ∀ i, Φ i ⟶ Φ i)
    (z : ∀ i, Φ i ⟶ Φ i) (B : ∀ a b, Born R fun i => ((Φ i).obj (π.X a)).X b) (h : ∀ a, IsBoundedChainControl 𝓛 0 (fun k i => (U k i).app (π.X a)) (fun i => (z i).app _) (B a))
    (mp : ∀ {a a'} (f : π.X a ⟶ π.X a') b, (B a b).Maps (B a' b) fun i => (((Φ i).map f).f b).hom)
    (sl : ∀ a, ∃ κ α β, u • 𝟙 (π.X a) = κ + α ≫ π.d (a - 1) a + π.d a (a + 1) ≫ β ∧ Fills (B a) fun i b => (((Φ i).map κ).f b).hom) :
    ∃ B', IsBoundedChainControl 𝓛 w (fun k i => (totMap (U k i)).app π) (fun i => (totMap (z i)).app π) B' ∧ Fills B' fun _ _ => (u ^ (2 * w + 1) • ·) := by
  obtain ⟨B', iff⟩ : ∃ B' : ∀ n, Born R fun i => ((tot (Φ i)).obj π).X n, ∀ {n A x},
      (B' n).P (A := A) x ↔ ∀ a b, a + b = n → (B a b).P fun i t => (pr (Φ i) π a b n).hom (x i t) :=
    ⟨fun n => .all fun a => .all fun b => .all fun _ : a + b = n => (B a b).comap fun i => (pr (Φ i) π a b n).hom, .rfl⟩
  have := fun a => (h a).proj
  refine ⟨B', ⟨?_, fun k n A x m => iff.2 fun a b e => ((h a).op k b (iff.1 m a b e)).of fun _ _ => (proj_totMap _ _ e _ _).symm, @fun n A x m => ?_,
    fun i n => ⟨fun f e _ => ⟨totDesc _ n fun a b => Projective.factorThru (totOf _ π a b n ≫ f) e, tot_ext fun a b s => by simp [totOf_desc_assoc s]⟩⟩,
    fun i n l => isZero_tot fun a b e => (lt_or_ge 0 b).elim ((h a).top i b) fun _ => Tot.isZero_obj (wi a (by omega))⟩, fun n A x bd => ?_⟩
  · rintro n _ rfl A x m
    exact iff.2 fun a b e => ((mp (π.d _ a) b (iff.1 m (a - 1) b (by omega))).add (((h a).d _ b (by omega) (iff.1 m a (b - 1) (by omega))).sign a.negOnePow)).of
      fun _ _ => (proj_total_d _ _ (by omega) (by omega) (by omega) _).symm
  · filter_upwards [(Finset.Icc (-w : ℤ) w).eventually_all.2 fun a _ => (h a).kill (iff.1 m a (n - a) (by omega))] with i e t
    rw [← sum_totOf_proj _ π wi (x i t), map_sum]
    exact Finset.sum_eq_zero fun a m => by rw [map_of, e a m, map_zero]
  let Low (c : ℤ) (x : ∀ i, A i → ((tot (Φ i)).obj π).X (n + 1)) := ∀ a b, a + b = n + 1 → a < c → (B a b).P fun i t => (pr (Φ i) π a b _).hom (x i t)
  have step {a x} (lo : Low a x) (bd : (B' (n + 1 + 1)).P fun i t => (((tot (Φ i)).obj π).d _ _).hom (x i t)) :
      ∃ y : ∀ i, A i → _, Low (a + 1) fun i t => u • x i t - (((tot (Φ i)).obj π).d n _).hom (y i t) := by
    obtain ⟨κ, α, β, eq, fl⟩ := sl a
    obtain ⟨b, s⟩ : ∃ b, a + b = n := ⟨n - a, by omega⟩
    have h₁ : (B a (b + 1 + 1)).P fun i t => (((Φ i).obj _).d _ _).hom ((pr (Φ i) π a (b + 1) _).hom (x i t)) :=
      (((iff.1 bd a _ (by omega)).sub (mp (π.d _ a) _ (lo (a - 1) _ (by omega) (by omega)))).sign a.negOnePow).of fun i t => by
        rw [proj_total_d (a := a - 1) _ _ (by omega) (by omega) rfl]; simp [smul_smul]
    obtain ⟨y, hy⟩ := fl b _ h₁
    refine ⟨fun i t => (totOf _ π (a - 1) (b + 1) n).hom ((((Φ i).map α).f _).hom ((pr _ π a _ _).hom (x i t))) +
      (totOf _ π a b n).hom (a.negOnePow • y i t + (((Φ i).map β).f _).hom ((pr _ π _ _ _).hom (x i t))), fun c e s' l => ?_⟩
    simp only [map_add, map_sub, map_smul, map_zsmul_unit, d_of _ π s rfl rfl, d_of _ π (show a - 1 + (b + 1) = n by omega) (sub_add_cancel a 1) rfl]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | _ : a = c ∧ e = b + 1 ∨ c = a - 1 ∧ e = b + 1 + 1 ∨ c < a - 1 := by omega
    all_goals simp (disch := omega) only [proj_totOf, proj_totOf_of_ne, smul_zero, add_zero, zero_add, sub_zero, comm_apply]
    · refine (hy.add (mp β _ (iff.1 bd _ _ (by omega)))).of fun i t => ?_
      have := congr((((Φ i).map $eq).f (b + 1)).hom ((pr (Φ i) π a _ _).hom (x i t)))
      simp at this
      rw [proj_total_d _ _ (by omega) rfl rfl, this]
      simp [smul_smul, Int.negOnePow_succ]; abel
    · exact ((lo _ _ s' (by omega)).smul u).sub ((mp α _ h₁).sign _)
    · exact (lo _ _ s' (by omega)).smul u
  have all (m : ℕ) : ∃ y : ∀ i, A i → _, Low (m - w) fun i t => u ^ m • x i t - (((tot (Φ i)).obj π).d n _).hom (y i t) := by
    induction m with
    | zero => exact ⟨0, fun a b _ l => (B a b).zero.of fun i _ => (ModuleCat.subsingleton_of_isZero (Tot.isZero_obj (Φ := Φ i) (wi a (by omega)))).elim _ _⟩
    | succ m ih =>
      obtain ⟨y, lo⟩ := ih
      obtain ⟨y', lo⟩ := step lo ((bd.smul (u ^ m)).of (by simp [d_d_apply_eq_zero₂]))
      exact ⟨fun i t => u • y i t + y' i t, fun a b s l => (lo a b s (by omega)).of fun i t => by simp only [map_add, map_sub, map_smul]; module⟩
  exact (all _).imp fun y lo => iff.2 fun a b s => (lt_or_ge _ _).elim (lo a b s) fun l =>
    (B a b).zero.of fun i _ => (ModuleCat.subsingleton_of_isZero (Tot.isZero_obj (Φ := Φ i) (wi a (by omega)))).elim _ _
end

end ArtinAllFields.EF.Op.BlockPoles
