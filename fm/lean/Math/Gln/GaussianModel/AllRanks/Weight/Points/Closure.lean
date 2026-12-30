import Gln.GaussianModel.AllRanks.Weight.Points.ConstantExtension
import Gln.GaussianModel.AllRanks.Weight.Points.ValuedFieldChains
import Gln.GaussianModel.AllRanks.Weight.Points.Kernels

namespace Grand.FunField

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms

variable {k : Lin} [Tensor k] [Complete k] [Maass.IsRich k] {E P : Type} [VField E] {G : Maass.HaarGroup} [NoncompactSpace G] [Divisible G]
  [MulAction G P] [Maass.Points G P]

omit [Maass.IsRich k] [NoncompactSpace G] [Divisible G] in
theorem exists_rational {k₁ : Lin} [Tensor k₁] {C : Maass.Curve k G P} {F₁ : FunField k₁ G} {F : FunField (lin E) G}
    (e₁ : C.Ext F₁.curve) (e : C.Ext F.curve) (m₁ : ∀ T ∈ C.frames, e₁.frame T ∈ F₁.var.frames) (m : ∀ T ∈ C.frames, e.frame T ∈ F.var.frames)
    (x : Point F₁.K (lin E)) (h : ∀ X : k.Sub Unit, e.emb X = F.emb (x (e₁.emb X))) :
    ∃ y : F.VPoint E, y.hom = .id E ∧ ∀ T ∈ C.frames, ∀ ψ, y.K (e.frame T) ψ = x ((e₁.frame T).K (ψ.about F₁.var.pt)) :=
  let ⟨y, a, b, c⟩ := exists_same_point e₁ e m₁ m (F.emb.toPoint.comp x) (fun _ => F.const_emb _) h
  ⟨rational y a b, rfl, fun T n ψ => F.emb.eq_iff.1 ((emb_rational ..).trans (c T n ψ))⟩

theorem VPoint.space_mem {F : FunField (lin E) G} [F.Line] (z : F.VPoint E) (i : z.hom = .id E) :
    z.space ∈ insert F.inf (Set.range fun b => (F.point b).space) := by
  have k {ι} [Finite ι] (X : (lin E).Sub ι) : z.pt (F.emb X) = X := by simp [i, ValuedFieldHom.id]
  obtain h | ⟨b, r, h⟩ := Line.all (z.pp.push F.emb) ⟨F.var.const_le, fun c => by obtain ⟨X, rfl⟩ := F.const_iff.1 c; exact congrArg _ (k X)⟩
    fun _ _ _ _ => F.const_emb _
  · exact .inl (VPoint.space_eq_inf.2 fun ι _ Y y => F.emb.eq_iff.1 (h ι Y y))
  · exact .inr ⟨⟨b, r⟩, .symm <| (z.space_eq_iff rfl).2 fun ι _ Y => F.emb.eq_iff.1 (by rw [k, emb_point]; exact h ι Y (F.field Y))⟩

theorem exists_closed (C : Maass.Curve k G P) [C.IsLine] (o : P) (j : SitedFieldEmbedding k (lin E)) :
    ∃ (L : Type) (_ : VField L) (_ : HasPure L) (φ : E →ᵥ L) (F : FunField (lin L) G) (_ : F.Line) (e : C.Ext F.curve), F.Closed ∧ e.pt o = 0 ∧
      (∀ x, F.var.Rational (e.pt x)) ∧ (∀ T ∈ C.frames, e.frame T ∈ F.var.frames) ∧
      ∀ {ι : Type} [Finite ι] (X : k.Sub ι), e.emb X = F.emb (linEmb φ.toOpHom (j X)) := by
  obtain ⟨E₀, _, _, ⟨d⟩⟩ : ∃ (E₀ : Type) (_ : VField E₀) (_ : HasPure E₀), Nonempty (E →ᵥ E₀) := ⟨HyperfilterUltrapower E, _, inferInstance, ⟨Ultra.diag _⟩⟩
  obtain ⟨F₀, _, e₀, -, r₀, m₀, c₀⟩ := exists_line C o ((linEmb d.toOpHom).comp j)
  obtain ⟨⟨L, φ, served⟩, closed⟩ := ConstantPreservingExtension.exists_closed (E := E₀) (J := ℕ ⊕ ℕ) (T := ℕ → ℝ × F₀.K.Sub Unit × ℝ)
    (fun t L _ φ z => ∃ y : F₀.VPoint L, y.hom = φ ∧ ∀ n, lenQuot (t n).1 (ran (z (.inl n)) ⊔ y.pt (t n).2.1) (z (.inr n)) = (t n).2.2)
    fun ψ ⟨y, a, b⟩ => ⟨y.push ψ, by simp [a], fun n => by rw [← b, ← lenQuot_map ψ]; simp [-lenQuot_map]⟩
  obtain ⟨F, _, e, z, r, m, c⟩ := exists_line C o ((linEmb φ.toOpHom).comp ((linEmb d.toOpHom).comp j))
  refine ⟨L, _, .of_hom φ, φ.comp d, F, _, e, ⟨fun x => ?_⟩, z, r, m, fun X => by simp [c, ValuedFieldHom.comp, linEmb_comp]⟩
  obtain ⟨M, _, x, rfl⟩ := x.exists_point
  have key (T : ℕ → _) (n : ∀ i, T i ∈ C.frames) (α : ℕ → _) (s : ℕ → ℝ) (a b : ℕ → L) : ∃ y : F.VPoint L, y.hom = .id L ∧ ∀ i,
      lenQuot (s i) (ran (y.hom (a i)) ⊔ y.K (e.frame (T i)) (α i)) (y.hom (b i)) =
        lenQuot (s i) (ran (x.hom (a i)) ⊔ x.K (e.frame (T i)) (α i)) (x.hom (b i)) := by
    obtain ⟨x₀, h₀, k₀⟩ : ∃ y : F₀.VPoint M, y.hom = x.hom.comp φ ∧ ∀ T ∈ C.frames, ∀ ψ, y.K (e₀.frame T) ψ = x.K (e.frame T) ψ := by
      obtain ⟨ρ, a, b⟩ := exists_same_hom e₀ e m₀ m (r₀ o) (F₀.constEmb (F.emb.comp (linEmb φ.toOpHom))) (by simp) (by simp [c, c₀])
      exact ⟨⟨x.hom.comp φ, x.pt.comp (ρ.emb.toPPoint.after (.id _) fun _ _ X => F₀.field X), fun X =>
        (congrArg (x.pt ·) (a (F₀.const_emb X))).trans (by simp [ValuedFieldHom.comp, linEmb_comp])⟩, rfl, fun T n ψ => congrArg (x.pt ·) (b T n ψ)⟩
    obtain ⟨N, ψ, q, u⟩ := exists_served (x.hom.comp φ)
    obtain ⟨χ, w⟩ := Limit.Chain.exists_through ψ x.hom fun a => q ▸ served_comp _ (served a)
    obtain ⟨x₁, h₁, k₁⟩ := x₀.exists_factor ψ N.hom (h₀ ▸ q.ge) (h₀ ▸ u)
    obtain ⟨y₀, h, k⟩ := closed (fun i => (s i, (e₀.frame (T i)).K ((α i).about F₀.var.pt),
      lenQuot (s i) (ran (x.hom (a i)) ⊔ x.K (e.frame (T i)) (α i)) (x.hom (b i)))) (Sum.elim a b) N χ
      (ValuedFieldHom.ext fun a => ψ.toOpHom.injective (by simp [w, u])) ⟨x₁, h₁, fun i => by
        rw [← lenQuot_map ψ, Hom.map_sup, k₁ _ (F₀.var.subbundle_kernel (m₀ _ (n i)) _), ← VPoint.K, k₀ _ (n i)]; simp [w, VPoint.K]⟩
    obtain ⟨y, h', k'⟩ := exists_rational e₀ e m₀ m y₀.pt fun X => by simp [c, c₀, h]
    exact ⟨y, h', fun i => by rw [k' _ (n i), h']; exact k i⟩
  have (t : Finset (ℝ × F.K.Sub Unit × 𝒪 L × ℕ)) : ∃ y : F.VPoint L, y.hom = .id L ∧ ∀ q ∈ t,
      |y.space.lenQuot q.1 q.2.1 q.2.2.1 - x.space.lenQuot q.1 q.2.1 q.2.2.1| ≤ |q.1| * 4 * (1 / (q.2.2.2 + 1)) := by
    obtain ⟨q, l⟩ := Set.countable_iff_exists_subset_range.1 t.countable_toSet
    choose T n α a b u h using fun i => Set.exists_mem_image.1 <| exists_test (S := e.frame '' C.frames) (Set.image_subset_iff.2 m)
      (fun w R c => let ⟨T, n, h⟩ := C.exists_frame w c; ⟨_, ⟨T, n, rfl⟩, by rwa [e.width_eq n, e.sites_eq n]⟩)
      (q i).1 (q i).2.1 (q i).2.2.1 (Nat.one_div_pos_of_nat (n := (q i).2.2.2))
    obtain ⟨y, o, k⟩ := key T n α (q · |>.1) a b
    refine ⟨y, o, fun _ p => ?_⟩
    obtain ⟨i, rfl⟩ := l p
    have := h i L y
    rw [k] at this
    grw [VPoint.lenQuot_space, VPoint.lenQuot_space, abs_sub_le, this, abs_sub_comm, h i M x]; linarith
  choose y i h using this
  refine mem_closure_of_tendsto (b := Filter.atTop) (Space.tendsto_iff.2 fun s B a => Metric.tendsto_nhds.2 fun ε p => ?_)
    (.of_forall fun t => (y t).space_mem (i t))
  obtain ⟨n, l⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (|s| * 4)).eventually_lt_const ((mul_zero _).trans_lt p)).exists
  exact (Filter.eventually_ge_atTop {(s, B, a, n)}).mono fun t m => (h t _ (m (Finset.mem_singleton_self _))).trans_lt l

end Grand.FunField
