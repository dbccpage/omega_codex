import Gln.GaussianModel.Cohomology.GenericBundles.ThreeHearts
import Gln.GaussianModel.Cohomology.GenericBundles.HeartRanksSieve

namespace GaussianCohomology.Angles.Sheaf

open CategoryTheory Limits RamanujanBound FormsAsCovers.Hall.Angles Formula Real Preadditive

variable {D D' : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {Q : D → Prop} {F : RankFn D}

section
variable {X Y : ℕ → D} {d : ∀ n, X (n + 1) ⟶ X n}

variable (Q X d) in
def Splices : Prop := ∃ (M : ℕ → D) (p : ∀ n, X n ⟶ M n) (i : ∀ n, M (n + 1) ⟶ X n), (∀ n, IsTri (i n) (p n)) ∧ (∀ n, p (n + 1) ≫ i n = d n) ∧ ∀ n, Q (M n)

theorem Splices.of_iso (h : Splices Q X d) (e : ∀ n, X n ≅ Y n) {f : ∀ n, Y (n + 1) ⟶ Y n} (k : ∀ n, (e _).inv ≫ d n ≫ (e n).hom = f n) : Splices Q Y f :=
  have ⟨M, p, i, t, c, q⟩ := h
  ⟨M, fun n => (e n).inv ≫ p n, fun n => i n ≫ (e n).hom, fun n => (t n).of_iso (.refl _) (e n) (.refl _), by simp [← k, ← c], q⟩

theorem Splices.map (h : Splices Q X d) (Φ : D ⥤ D') [Φ.CommShift ℤ] [Φ.IsTriangulated] {Q' : D' → Prop} (k : ∀ E, Q E → Q' (Φ.obj E)) :
    Splices Q' (Φ.obj <| X ·) (Φ.map <| d ·) :=
  have ⟨_, _, _, t, c, q⟩ := h
  ⟨_, _, _, fun n => (t n).map Φ, by simp [← c], fun n => k _ (q n)⟩

theorem Splices.rank_add (h : Splices Q X d) (k : ∀ E, Q E → F.dim (E⟦(1 : ℤ)⟧) = 0 ∧ F.dim (E⟦(-1 : ℤ)⟧) = 0) (n) :
    F.r (d (n + 1)) + F.r (d n) = F.dim (X (n + 1)) := by
  obtain ⟨M, p, i, t, c, q⟩ := h
  rw [← c, ← c, F.onto_comp (F.onto' (t _) (k _ (q _)).1), F.comp_inj _ (F.inj' (t n) (k _ (q _)).2), F.exact (t _)]
end

variable {A R ι κ : Type} [Ring A] [Ring R] [Norm R] [Neumann R] [Fintype ι] [Fintype κ] {X : D} {α : Operates A X} {c : ℝ} {φ : A →+* R} {x y : R}
  {Y : ι → D} {Z : κ → D} (ρ : ∀ a, Retract (Y a) X) (τ : ∀ b, Retract (Z b) X) {g : ∀ a b, Y a ⟶ Z b} {w : Matrix ι κ A}

theorem rank_retract {Y Z X' : D} (ρ : Retract Y X) (τ : Retract Z X') (f : Y ⟶ Z) : F.r (ρ.r ≫ f ≫ τ.i) = F.r f :=
  (F.le_of_eq_comp ρ.r τ.i).antisymm (F.le_of_eq_comp ρ.i τ.r)

theorem dim_eq (h : Realises α F c φ x) {Y : D} (ρ : Retract Y X) {v} (k : α.act v = ρ.r ≫ ρ.i) : F.dim Y = c * ‖φ v * x‖ := by
  have := rank_retract (F := F) (ρ.trans ⟨biproduct.ι (fun _ => X) (), biproduct.π _ (), by simp⟩) (ρ.trans ⟨biproduct.ι (fun _ => X) (), biproduct.π _ (), by simp⟩) (𝟙 _)
  refine this.symm.trans (.trans (congrArg _ ?_) ((h.rank (.of fun _ _ : Unit => v)).trans ?_))
  · ext; simp [Operates.mat, k]
  · simp [mrank_unique]

variable (words : ∀ a b, α.act (w a b) = (ρ a).r ≫ g a b ≫ (τ b).i)
include words

theorem rank_eq (h : Realises α F c φ x) : F.r (biproduct.matrix g) = c * mrank (w.map (φ · * x)) := by
  rw [← h.rank, ← rank_retract ⟨biproduct.map (ρ · |>.i), biproduct.map (ρ · |>.r), by ext; simp⟩ ⟨biproduct.map (τ · |>.i), biproduct.map (τ · |>.r), by ext; simp⟩]
  congr 1; ext; simp [Operates.mat, words]

theorem moderate [IsTriangulated D] {σ : Stability D} (pos : 0 < c) (hx : Realises α (σ.rankFn (π / 3)) c φ x) (hy : Realises α (σ.rankFn (-(π / 3))) c φ y)
    {b} (one : ∀ a, a = b) {v} (idem : φ v * φ v = φ v) (top : α.act v = (τ b).r ≫ (τ b).i) {M} {p : ⨁ Z ⟶ M} (low : σ.below (π / 12) (⨁ Z)) (high : σ.above (-(π / 12)) M)
    (ex : ∀ θ ≥ -(π / 3), (σ.rankFn θ).IsExact (biproduct.matrix g) p) : Moderate φ.range x y 6 0 (R ∙ φ v) (⨆ a, R ∙ φ (w a b)) := by
  rintro W h - l
  obtain ⟨t, rfl⟩ := h.lift φ le_rfl
  have U : (System.top.img v).space φ = R ∙ φ v := by simp [img_top]
  simp only [add_zero]
  constructor
  · obtain ⟨_, u, k⟩ := exists_detects α t
    have e : Generates α (System.top.img v) (τ b).i := fun _ z => by
      change (∃ u : Unit → _, (∀ k : Empty, _) ∧ ∑ i : Unit, u i ≫ α.act (1 * v) = z) ↔ _
      exact ⟨fun ⟨u, _, e⟩ => ⟨u () ≫ (τ b).r, by simpa [top] using e⟩, fun ⟨u, e⟩ => ⟨fun _ => z, nofun, by simp [← e, top]⟩⟩
    have := slope_quotient (low.retract ⟨biproduct.ι Z b, biproduct.π Z b, by simp⟩) ((τ b).i ≫ u)
    rw [hx.exc e k, hy.exc e k, U] at this
    exact le_of_mul_le_mul_left (by linarith) pos
  · let s : System A := ⟨(w · b), (0 : Matrix ι Empty A)⟩
    have V : s.space φ = ⨆ a, R ∙ φ (w a b) := by
      ext; simp [s, System.mem_mk, ← Submodule.span_range_eq_iSup, Submodule.mem_span_range_iff_exists_fun]
    have holds {E} (z : E ⟶ X) : Holds (α.on E) s z ↔ ∃ u : ι → (E ⟶ X), ∑ a, u a ≫ α.act (w a b) = z := exists_congr fun _ => and_iff_right nofun
    obtain ⟨_, e, gen⟩ := exists_generates α (t.img v)
    obtain ⟨_, f, k⟩ := exists_generates α s
    obtain ⟨_, u, tri⟩ := IsTri.cone f
    have fixed : e ≫ (τ b).r ≫ (τ b).i = e := by
      obtain ⟨u, -, rfl⟩ := (gen e).2 ⟨𝟙 _, by simp⟩
      simp [System.img, α.mul, top, sum_comp]
    have key (θ) (l : θ ≥ -(π / 3)) : (σ.rankFn θ).r (e ≫ (τ b).r ≫ biproduct.ι Z b ≫ p) = (σ.rankFn θ).r (e ≫ u) := by
      have := Unique.mk ⟨b⟩ one
      have m : f ≫ (τ b).r ≫ biproduct.ι Z b ≫ p = 0 := by
        have z (a) : g a b ≫ biproduct.ι Z b ≫ p = 0 := by
          simpa [biproduct.lift_eq, Fintype.sum_subsingleton _ b, -Finset.univ_unique] using biproduct.ι Y a ≫= (ex θ l).zero
        obtain ⟨u, e⟩ := (holds f).1 ((k f).2 ⟨𝟙 _, by simp⟩)
        simp [← e, sum_comp, words, z]
      have n : biproduct.matrix g ≫ biproduct.π Z b ≫ (τ b).i ≫ u = 0 := by
        simp only [← Category.assoc]
        exact (k.detects tri _).1 ((holds _).2 ⟨fun a => biproduct.π Y a ≫ (ρ a).i, by simp [words, biproduct.desc_eq, sum_comp]⟩)
      refine le_antisymm ?_ ?_
      · simpa [m, RankFn.zero] using ((σ.rankFn θ).isExact tri).ghost e ((τ b).r ≫ biproduct.ι Z b ≫ p)
      · simpa only [n, RankFn.zero, Category.assoc, biproduct.ι_π_self_assoc, reassoc_of% fixed, add_zero] using (ex θ l).ghost (e ≫ (τ b).r ≫ biproduct.ι Z b) (biproduct.π Z b ≫ (τ b).i ≫ u)
    have := slope_sub high (e ≫ (τ b).r ≫ biproduct.ι Z b ≫ p)
    have W : (t.img v).space φ = t.space φ := by
      have k (u) (m : u ∈ t.space φ) : u * φ v = u := by obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 (l m); simp [mul_assoc, idem]
      exact (t.space_img ..).trans (le_antisymm (img_le.2 fun u m => (k u m).symm ▸ m) fun u m => k u m ▸ mul_mem_img m)
    rw [key _ le_rfl, key _ (by linarith [pi_pos]), hx.exc gen (k.detects tri), hy.exc gen (k.detects tri), V, W] at this
    exact le_of_mul_le_mul_left (by linarith) pos

end GaussianCohomology.Angles.Sheaf
