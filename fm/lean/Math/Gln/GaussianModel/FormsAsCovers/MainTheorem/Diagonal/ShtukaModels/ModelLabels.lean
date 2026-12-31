import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibredMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Ratios
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.CompositumMaps

noncomputable section

namespace FormsAsCovers.Summit

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Powers FormsAsCovers.Summit.Diagonal.True OpHom
open Grand.Variety hiding Term
open scoped Pointwise Grand.Volume

variable {P P' ι : Type} {d n : ℕ} [Limit.Divisors P'] {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι] {g : ι → GL (Fin n) 𝔸}
  {π : P' → P'} {ε : ℝ}

namespace Diagonal.True

theorem Under.exists_near {k F : Type} [OpField k] [OpField F] [Consts k F] [HasPoints k F] {N s : Set F} (const : ∀ a, emb k F a ∈ field s) :
    Under k ε (insert 1 N) (field s) → ∃ y, ‖y‖ ≤ 3 * ε ∧ ∀ a ∈ N, ∃ b ∈ field s, y ∣ a - b := by
  rintro ⟨_, w, ⟨d, rfl⟩, small, h⟩
  replace h (a m) := (h a m).imp fun _ => And.imp_left <|
    Submodule.span_induction (p := fun a _ => a ∈ field s) (fun _ => id) (zero_mem _) (fun _ _ _ _ => add_mem) fun _ _ _ x => mul_mem x (const _)
  obtain ⟨r, m, near⟩ := h 1 (.inl rfl)
  replace near := (Seeds.norm_le_of_dvd near).trans small
  obtain ⟨c, l, u, e⟩ := exists_isUnit_add (K := k) r
  obtain ⟨y, x, z, le⟩ := exists_gcd w (u - d)
  rw [mul_one] at near
  have : ‖u.1 - d‖ ≤ 2 * ε := by grw [e, add_sub_right_comm, norm_add_le, norm_sub_rev, OpHom.rank_map]; linarith [norm_sub_norm_le d.1 r, isUnit_iff_rank.1 d.isUnit]
  refine ⟨d⁻¹.1 * y, by grw [rank_mul_le_right]; linarith, fun a i => let ⟨b, k, dvd⟩ := h a (.inr i); ⟨u⁻¹.1 * b, mul_mem ((isSub_field s).2 (e ▸ add_mem m (const c))) k, ?_⟩⟩
  simpa [sub_mul, mul_sub] using mul_dvd_mul_left d⁻¹.1 (((Dvd.intro _ x).trans dvd).add ((Dvd.intro _ z).mul_right (u⁻¹.1 * b)))

namespace Fibred

set_option allowUnsafeReducibility true in
attribute [local reducible] Model.line

open FormsAsCovers.Summit.Line

variable {X : Model P' d} {B : Fibred 𝓖 X ι}

theorem mem_line_core_of_mem_core {a} : a ∈ B.core → old X a ∈ B.line.core :=
  map_mem_field _ (by rintro _ (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, a, rfl⟩); exacts [B.line.small_mem ⟨_, B.emb_lineBase_eq_line_inclusion a⟩, B.line.factor_mem i a])

theorem IsPlain.line (h : B.IsPlain) : B.line.IsPlain where
  add a b := (congrArg (old X) (h.add a b)).trans (map_mul ..)
  chart w := let ⟨m, φ, e, h⟩ := h.chart w; ⟨m, _, ((X.toLine.maps m).x φ).symm.trans (congrArg (old X) e), fun V v => let ⟨q, u, k, c⟩ := h _ ((X.slow m).tendsto_emb_image_sections v)
    ⟨old X q, u.map _, by simpa using k, mem_of_eq_of_mem (map_mul ..).symm (mem_line_core_of_mem_core c)⟩⟩
  pad m _ p := (h.pad m p).mono fun i ⟨y, l, h⟩ => ⟨old X y, by simpa, by
    rintro D _ ⟨_, ⟨φ, k, rfl⟩, _, ⟨b, j, rfl⟩, rfl⟩
    obtain ⟨w, f, c, dvd⟩ := h (· φ.1) _ ⟨_, ⟨φ.1, ⟨k.1.1, fun _ => le_rfl⟩, rfl⟩, b, j, rfl⟩
    refine ⟨w, _, mul_mem (mem_line_core_of_mem_core c) (B.line.small_mem ⟨_, B.line_new φ.2⟩), ((map_dvd (old X) dvd).mul_right (new X φ.2)).trans (dvd_of_eq ?_)⟩
    simp only [map_sub, map_mul, sub_mul]
    exact congrArg₂ _ ((mul_assoc ..).trans ((rational X.k X.F ℚ).commute ..)).symm (mul_assoc ..)⟩
  ratio a m := image_singleton (f := id) ▸ isRatio_of_generated (X.slow B.stage).chart.variety (.id _) (fun _ => rfl) (S := range (new X) ∪ old X '' B.core) (by
      rintro _ (⟨q, rfl⟩ | ⟨s, m, rfl⟩)
      exacts [by simpa [monomial] using! isRatio_scalar (X.slow B.stage).chart.variety (0, q), isRatio_line _ _ (h.ratio s m)]) (finite_singleton a) <|
    forall_eq.2 <| generated_of_field (s := range (new X) ∪ old X '' B.core) (fun _ => .mem) <| field_le (isSub_field (range (new X) ∪ old X '' B.core)) (union_subset
      (range_subset_iff.2 (mem_field_line (rational X.k B.Ω ℚ) (emb B.LineBase X.line.F) (fun q => subset_field _ (.inl ⟨q, (B.line_new q).symm⟩))
        fun s => subset_field _ (.inr ⟨_, B.small_mem ⟨s, rfl⟩, (B.emb_lineBase_eq_line_inclusion s).symm⟩)))
      (iUnion_subset fun i => range_subset_iff.2 fun s => subset_field _ (.inr ⟨_, B.factor_mem i s, rfl⟩))) m

theorem line_ext {K F G : Type} [OpField K] [OpField F] [OpField G] [Consts K F] [HasPoints K F] [Algebra ℚ K] (R : Rational K F ℚ) (φ ψ : R.G →ₒ G)
    (new : ∀ q, φ (R.x q) = ψ (R.x q)) (old : ∀ s, φ (emb F R.G s) = ψ (emb F R.G s)) (a) : φ a = ψ a :=
  field_le (isSub_eq φ.toRingHom ψ.toRingHom) le_rfl (mem_field_line R (.id _) (subset_field _ <| new ·) (subset_field _ <| old ·) a)

abbrev Flows.line (Φ : B.Flows) : B.line.Flows := Φ.exists_line.choose

theorem Flows.IsLabel.exists_line {Φ : B.Flows} {φ} (h : Φ.IsLabel g π φ) :
    ∃ ψ, Φ.line.IsLabel g (Prod.map π id) ψ ∧ (∀ s, ψ (old X s) = old X (φ s)) ∧ ∀ q, ψ (new X q) = new X q := by
  obtain ⟨ψ, e⟩ := exists_line_flow φ 1
  simp only [one_pos, one_smul, forall_const] at e
  have small := line_ext (rational X.k B.Ω ℚ) (ψ.comp (emb B.LineBase _)) (emb B.LineBase _) (fun q => (congrArg ψ (B.line_new q)).trans ((e.2 q).trans (B.line_new q).symm))
    fun s => (congrArg ψ (B.emb_lineBase_eq_line_inclusion s)).trans (by rw [e.1, h.small]; exact (B.emb_lineBase_eq_line_inclusion s).symm)
  refine ⟨ψ, ⟨⟨one_pos, fun a => ⟨a, B.line_tower a ▸ (small _).symm⟩, ?_, fun k => ?_⟩, small, fun i s => (e.1 _).trans (congrArg _ (h.factor i s)),
    fun {t} p => have k := Φ.exists_line.choose_spec t p; line_ext (rational X.k X.F ℚ) (ψ.comp (Φ.line.hom t)) ((Φ.line.hom t).comp ψ)
      (by simp only [comp_apply, k, e, implies_true]) (by simp only [comp_apply, k, e, h.flow p, implies_true]), ?_⟩, e⟩
  · obtain ⟨C, z, l⟩ := h.weak
    exact ⟨C + 1, by positivity, fun p => by simp only [Prod.map, id]; nlinarith [l p.1, X.weak_pos p.1, abs_nonneg p.2]⟩
  · obtain ⟨m, f, maps, val⟩ := h.maps k
    exact ⟨m, f.prodMap (.id ℚ), ⟨fun φ => (map_mul ψ ..).trans (congrArg₂ (· * ·) (e.2 _) ((e.1 _).trans (congrArg _ (maps.x φ.1)))),
      ((X.slow m).tendsto_emb_image_sections.comp maps.base).congr fun _ => (image_comm e.1).symm⟩, fun y φ => (congrArg (· + φ.2 * y.2) ((val y.1 φ.1).trans (one_mul _))).trans (one_mul _).symm⟩
  obtain ⟨C, z, l⟩ := h.bound
  exact ⟨C + 1, by positivity, fun p => by simp only [majorant_eq, Prod.map, id]; nlinarith [l p.1, Limit.majorant_pos p.1, abs_nonneg p.2]⟩

variable (B) in
def toLine : Hom (B₀ := B) (B := B.line) :=
  letI := B.line.upper
  have h := Variety.exists_lift (emb B.Large X.line.F) ((old X).comp (emb B.L _)) fun a => B.mem_range_emb_large ⟨a, rfl⟩
  { j := h.choose
    hom := old X
    const a := (h.choose_spec a).symm
    shadow a s ε p := by
      let R := rational X.k X.F ℚ
      choose w k using fun q : ℚ => B.le (B.const ⟨algebraMap ℚ X.k q, rfl⟩)
      obtain ⟨t, (e : UltraPower.map late (emb B.L X.F) t = R.lim (emb B.Large X.line.F a))⟩ := field_le ((isSub_range (UltraPower.map late (emb B.L X.F)).toRingHom).comap R.lim.toRingHom)
        (union_subset (forall_mem_image.2 (forall_mem_range.2 fun s => ⟨.diag late s, (UltraPower.map_diag ..).trans (R.limEmb₂ _).symm⟩))
          (range_subset_iff.2 fun q => ⟨.mk late (w <| chi · q), .trans (by simp [k, Line.rat]) (R.lim_x q).symm⟩)) (B.range_large.le ⟨a, rfl⟩)
      obtain ⟨t, rfl⟩ := UltraPower.mk_surjective late t
      have lim (x) : Tendsto (fun i => ‖x * emb B.L X.F (t i)‖) late (𝓝 ‖old X x * emb B.Large _ a‖) := by
        rw [← R.lim.rank_map, map_mul, ← e, R.limEmb₂, UltraPower.map_mk, ← map_mul]; exact UltraPower.tendsto_rank ..
      obtain ⟨i, x, y⟩ := (((lim 1).eventually_const_le (sub_lt_self _ p)).and (s.eventually_all.2 fun x _ => (lim x).eventually_le_const (lt_add_of_pos_right _ p))).exists
      rw [map_one, one_mul, one_mul, (emb B.L X.F).rank_map] at x
      exact ⟨t i, ((emb B.Large X.line.F).rank_map a).ge.trans (sub_le_iff_le_add.1 x), y⟩
    factor _ _ := rfl
    box := fun ⟨pos, U, v, card, box⟩ => ⟨pos, U, (old X <| v ·), card, fun φ i => ⟨(box φ i).1.map _, ((exists_line_point _ B.T.Δ).choose_spec.1 _).trans
      (by rw [(box φ i).2.1, UltraPower.map_diag]), _, (box φ i).2.2, map_mul ..⟩⟩ }

def Hom.trans {P₁ P₂ : Type} [Limit.Divisors P₁] [Limit.Divisors P₂] {d₁ d₂} {X₁ : Model P₁ d₁} {X₂ : Model P₂ d₂} {B₁ : Fibred 𝓖 X₁ ι} {B₂ : Fibred 𝓖 X₂ ι}
    (φ : Hom (B₀ := B) (B := B₁)) (ψ : Hom (B₀ := B₁) (B := B₂)) : Hom (B₀ := B) (B := B₂) :=
  ⟨φ.1.trans ψ.1, fun i s => (congrArg _ (φ.factor i s)).trans (ψ.factor i s), fun h => (image_comp ψ.hom φ.hom _).symm.subst (ψ.box (φ.box h))⟩

end Fibred
end Diagonal.True

variable [FormsAsCovers.Graph.Meets d P] {W : Counted P} (H : W.Fibres 𝓖 ι)

structure Source.Fibres.IsLabel {W : Source d} (H : W.Fibres 𝓖 ι) (g : ι → GL (Fin n) 𝔸) (σ : SitedFieldEmbedding W.Ω W.Ω) : Prop where
  base {κ : Type} [Finite κ] (X : Lin.Sub _ κ) : σ (H.hom.emb X) = H.hom.emb X
  factor {κ : Type} [Finite κ] (i) (X : Lin.Sub _ κ) : σ (H.emb i X) = H.emb i (Sht.act _ (g i) X)
  flow {κ : Type} [Finite κ] {t : ℝ} : 0 < t → ∀ X : Lin.Sub _ κ, σ (W.φ.emb t X) = W.φ.emb t (σ X)

namespace Counted

section
variable {W : Source d} (H : W.Fibres 𝓖 ι)

theorem field_wide : field ({a : Op W.Ω | H.wide a.graph} ∪ ⋃ i, range (ofFEmb (H.emb i))) = ⊤ :=
  field_eq_top _ (swaps_range W.K _) (range_subset_iff.2 fun a => subset_field _ (.inl (wide_const H a)))
    (by rintro g _ (m | ⟨_, ⟨i, rfl⟩, a, rfl⟩); exacts [.inl (by simpa using H.wide.perm_mem g m), .inr (mem_iUnion.2 ⟨i, g • a, map_smul ..⟩)])
    fun T h _ => H.top.ge.trans (sup_le (le_of_graphs W.k (wide_const H) fun a m => h a (.inl m)) (iSup_le fun i => range_le_of_graphs fun a =>
      h _ (.inr (mem_iUnion.2 ⟨i, a, rfl⟩)))) trivial

theorem exists_isLabel (legs : ∀ i (X : Lin.Sub _ (Unit ⊕ Unit)), Blur.Dense.legFunctions (matrices L) n X → Sht.act _ (g i) X = X)
    (flow : ∀ i, ∀ t > 0, ∀ X : Lin.Sub _ (Unit ⊕ Unit), Sht.act _ (g i) (𝓖.factor.φ.emb t X) = 𝓖.factor.φ.emb t (Sht.act _ (g i) X)) :
    ∃ σ, (∀ a : Op W.Ω, H.wide a.graph → ofFEmb σ a = a) ∧ H.IsLabel g σ := by
  classical
  have (l : Finset ι) : ∃ φ : Op W.Ω →ₒ Op W.Ω, (∀ a, H.wide a.graph → φ a = a) ∧
      ∀ i s, φ (ofFEmb (H.emb i) s) = ofFEmb (H.emb i) (if i ∈ l then ofFEmb (Sht.act _ (g i)) s else s) := by
    refine l.induction ⟨.id _, fun _ _ => rfl, fun _ _ => by simp⟩ fun i l new ⟨φ, fix, old⟩ => ?_
    obtain ⟨T, wide, rest, apart⟩ := H.apart i
    obtain ⟨K, _, c, e⟩ := exists_graphs_eq W.k ((H.const i).trans ((H.legs i).trans (H.le.trans wide)))
    obtain ⟨j, const⟩ := Variety.exists_lift c ((ofFEmb (H.emb i)).comp (emb (Legs 𝓖) _)) fun a => e.ge (wide (H.le (H.legs i ((range_graph_iff _).2 ⟨a, by rw [ofFEmb_comp]; rfl⟩))))
    let _ : Consts (Legs 𝓖) K := ⟨j⟩
    have : Serves (Legs 𝓖) K := ((swaps_range W.K W.F).mono ((below H i).trans (range_subset_iff.2 fun a => mem_range.2 ⟨a, congrArg (emb _ W.F) (const a)⟩))).serves ((emb _ W.F).comp c)
    have same (a) : ofFEmb (Sht.act _ (g i)) (emb (Legs 𝓖) _ a) = emb (Legs 𝓖) _ a :=
      Op.graph_inj.1 ((Laurent.graph_ofFEmb ..).trans (legs i _ ((Blur.True.ground 𝓖).k.range_incl.le ((range_graph_iff _).2 ⟨a, rfl⟩))))
    have pair (τ : Op (Sht (matrices L) n) →ₒ _) (same : ∀ a, τ (emb (Legs 𝓖) _ a) = emb _ _ a) : IsPair (Legs 𝓖) ((ofFEmb (H.emb i)).comp τ).toRingHom c.toRingHom :=
      ⟨fun a => (congrArg (ofFEmb (H.emb i)) (same a)).trans (const a).symm, free_hom c, fun {z _ _} p h t =>
        c.rank_map t ▸ apart (z := τ z) p (fun b => by rw [← same, ← map_mul, τ.rank_map]; exact h b) _ (e.le ⟨t, rfl⟩)⟩
    have other {j} (h : j ≠ i) (s) := e.ge (rest j h ((range_graph_iff _).2 ⟨s, rfl⟩))
    have top : field (range (ofFEmb (H.emb i)) ∪ range c) = ⊤ := top_unique <| field_wide H ▸ field_mono (union_subset (fun _ m => .inr (e.ge (wide m)))
      (iUnion_subset fun j => range_subset_iff.2 fun s => (eq_or_ne j i).imp (fun e : j = i => e ▸ mem_range_self s) (other · s)))
    obtain ⟨χ, x, y⟩ := (pair (.id _) fun _ => rfl).exists_hom (isAmenable 𝓖 H.two) (pair _ same) top
    replace x (s) : χ (ofFEmb (H.emb i) s) = ofFEmb (H.emb i) (ofFEmb (Sht.act _ (g i)) s) := x s
    replace y : ∀ a ∈ range c, χ a = a := forall_mem_range.2 y
    obtain ⟨ψ, eq⟩ := exists_opHom χ top (by rintro γ _ (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> rw [← map_smul] <;> simp only [x, y, mem_range_self] <;> simp only [map_smul])
    refine ⟨φ.comp ψ, fun a m => by rw [comp_apply, eq, y a (e.ge (wide m)), fix a m], fun j s => ?_⟩
    obtain rfl | h := eq_or_ne j i
    exacts [by simp [eq, x, old, new], by simp [eq, y _ (other h s), old, h]]
  obtain ⟨φ, fix, e⟩ := this .univ
  obtain ⟨σ, rfl⟩ := ofFEmb_bijective.2 φ
  simp only [Finset.mem_univ, ite_true] at e
  have ext {F : Lin} [Tensor F] [Complete F] [Products F] (α β : SitedFieldEmbedding F W.Ω) (h : ∀ a, ofFEmb α a = ofFEmb β a) : α = β := ofFEmb_bijective.1 (OpHom.ext h)
  refine ⟨σ, fix, fun X => congr($(ext (σ.comp H.hom.emb) H.hom.emb fun a => by simp [ofFEmb_comp, fix _ (wide_base H a)]) X),
    fun i X => congr($(ext (σ.comp (H.emb i)) ((H.emb i).comp (Sht.act _ (g i))) (by simp [ofFEmb_comp, e])) X),
    fun {_ _ t} p X => congr($(ext (σ.comp (W.φ.emb t)) ((W.φ.emb t).comp σ) fun a => ?_) X)⟩
  refine field_le (isSub_eq (ofFEmb _).toRingHom (ofFEmb _).toRingHom) (fun a m => show ofFEmb _ a = ofFEmb _ a from ?_) ((field_wide H).ge (Subring.mem_top a))
  simp only [ofFEmb_comp, comp_apply]
  obtain m | ⟨_, ⟨i, rfl⟩, s, rfl⟩ := m
  · rw [fix a m, fix _ (by simpa using H.stable p _ m)]
  have k (s) : ofFEmb (W.φ.emb t) (ofFEmb (H.emb i) s) = ofFEmb (H.emb i) (ofFEmb (𝓖.factor.φ.emb t) s) := Op.graph_inj.1 <| by
    simp only [Laurent.graph_ofFEmb]; exact (H.transfer (fun 𝓕 σ => ∀ X : Lin.Sub _ (Unit ⊕ Unit), σ (𝓕.φ.emb t X) = W.φ.emb t (σ X)) i (fun X => W.𝓚.flow _ p X) _).symm
  rw [k, e, e, k]
  exact congrArg _ (Op.graph_inj.1 (by simp only [Laurent.graph_ofFEmb]; exact flow i t p _))

end

variable {H} {C : H.base.Small} {A : W.Atlas} (Y : A.Places P') (h : IsGood P' H C A) (S : Split H C A)

theorem IsGood.isLabel (stable : A.IsStable) {f : W.Hom W.toSource} (k : H.IsLabel g f.emb) (exp : ∀ ψ, f.exp (H.hom.exp ψ) = H.hom.exp ψ)
    (maps : ∀ m, ∀ᶠ j in atTop, f.Maps (A.piece m) (A.piece j)) (val : ∀ p ψ, Y.val p (f.exp ψ) = Y.val (π p) ψ)
    (bound : ∃ C > 0, ∀ p, Limit.majorant (π p) ≤ C * Limit.majorant p ∧ Y.weak (π p) ≤ C * Y.weak p) : (h.flows Y S stable).IsLabel g π f.change.hom := by
  have small (a) : f.change.hom (emb (C.Field H.hom) _ a) = emb _ _ a := field_le (isSub_eq f.change.hom.toRingHom (.id _)) le_rfl
    (C.range_le H.hom (s := {a | f.change.hom a = a}) (fun a => (f.change_emb _).trans (congrArg _ (Op.graph_inj.1 (by simp [k.base])))) (fun ψ => (f.change_x _).trans (congrArg _ (exp ψ))) ⟨a, rfl⟩)
  obtain ⟨c, z, l⟩ := bound
  refine ⟨⟨one_pos, fun a => ⟨a, C.tower H.hom a ▸ (small _).symm⟩, ⟨c, z, (l · |>.2)⟩, fun m => (maps m).exists.imp fun _ m => ⟨_, m.chart, fun p ψ => (val p ψ.1).trans (one_mul _).symm⟩⟩,
    small, fun i s => (f.change_emb _).trans (congrArg (emb _ W.F) (Op.graph_inj.1 (by simp [k.factor]))), fun {t} p =>
      DFunLike.congr_fun (f := f.change.hom.comp (W.flow t)) (g := (W.flow t).comp f.change.hom) (Laurent.Generates.ext W.scalars.generates ?_), c, z.le, (l · |>.1)⟩
  rintro (a | ψ) <;> simp only [Sum.elim_inl, Sum.elim_inr, comp_apply, W.flow_emb p, W.flow_x p, f.change_emb, f.change_x, map_rat_smul]
  exact congrArg _ (Op.graph_inj.1 (by simp [k.flow (t := t) (mod_cast p)]))

variable (H C P') in
theorem eventually_isPlain (gen : ∀ j, HasGenerators (W.𝓕 j).k) (upper : H.hom.emb.range ≤ ⨆ j, (W.𝓚.emb j).range) :
    ∀ᶠ A in W.models, ∀ (Y : A.Places P') (h : IsGood P' H C A) S, (h.fibred Y S).IsPlain := W.eventually_isRatio.mono fun A ratio Y h S => by
  let B := h.fibred Y S
  have word (φ j) : emb _ W.F (W.𝓚.unit φ j) ∈ B.core := by
    simp only [Compositum.unit, Compositum.word, Pi.list_prod_apply, map_list_prod, List.map_map]
    refine list_prod_mem (List.forall_mem_map.2 fun t _ => ?_)
    obtain ⟨i, rfl⟩ | o := em (t ∈ range H.index)
    · exact ((H.eq i).symm.subst (motive := fun x : Σ 𝓕 : Factor, SitedFieldEmbedding 𝓕.F W.Ω => ∀ a, emb _ W.F (ofFEmb x.2 a) ∈ B.core) (B.factor_mem i)) _
    obtain ⟨a, e⟩ := range_mono (H.lower t o) ⟨Volume.ofMap ((W.𝓕 t).u (φ t) j).rep.1, rfl⟩
    exact B.small_mem ⟨_, (C.emb_compatibility _ a).trans (congrArg _ e)⟩
  refine ⟨fun a b => (congrArg W.x (S.σ.map_add a b)).trans (W.x.map_add_eq_mul ..), fun w => ?_, fun m ε p => ?_, fun a m => ?_⟩
  · obtain ⟨⟨m, ψ, i, rfl⟩, k, low, -⟩ := And.intro (S.onto w) h.stage
    obtain ⟨ρ, j, (e : H.hom.exp ρ = _)⟩ := S.sub m ψ i
    have mem : S.σ (S.π ψ) ∈ (A.piece (max m k)).V := by simpa [e] using sub_mem (A.mono (le_max_left m k) i) (A.mono (le_max_right m k) (low ⟨ρ, j⟩))
    refine ⟨_, ⟨_, mem⟩, (A.piece _).x _, fun V v => let ⟨j, k⟩ := (((A.piece _).quot mem).eventually_mem v).exists
      ⟨_, (W.x.val_isUnit _).mul ((W.isUnit_unit ..).map _), k, ?_⟩⟩
    show W.x _ * _ ∈ _; rw [← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]; exact word _ _
  · obtain ⟨η, z, rows⟩ := H.exists_rows (C.consts_subset H.hom) (fun a => ⟨_, C.emb_compatibility _ a⟩) (div_pos p three_pos)
    obtain ⟨t, k⟩ := (A.piece m).exists_terms
    refine (k η z).mono fun i ⟨thin, terms⟩ => ?_
    obtain ⟨j, X, M, rep, one, sub, tiny⟩ := thin.2.exists
    obtain ⟨R, -, under⟩ := rows _ ⟨X, M, rep, one, insert_subset one sub, tiny⟩
    have all (l) : tensAll (fun i => H.f i '' R i) l ⊆ B.core := l.rec (by simp [tensAll]) fun i _ h =>
      tens_subset.2 fun _ m => forall_mem_image.2 fun a _ => mul_mem (B.copy_mem _ _ (h m)) (B.copy_mem _ _ (B.factor_mem i a))
    rw [image_insert_eq, map_one] at under
    obtain ⟨y, l, near⟩ := (under.toField (k := W.K) (fun a => B.small_mem ⟨a, rfl⟩) (all _)).exists_near fun a => B.small_mem (B.const ⟨a, rfl⟩)
    obtain ⟨γ, e⟩ := exists_move_on TestsBoundedBy.odd ((t i).countable_toSet.image (emb _ W.F ·.2))
    refine ⟨γ⁻¹ • y, by rw [rank_smul]; linarith, ?_⟩
    rintro D _ ⟨_, ⟨ψ, -, rfl⟩, b, k, rfl⟩
    obtain ⟨p, mem, rfl⟩ := terms b k
    obtain ⟨⟨f, c, dvd⟩, ρ, low, (eq : H.hom.exp ρ = _)⟩ := And.intro (near _ ⟨_, ⟨_, ⟨p, mem, rfl⟩, rfl⟩, rfl⟩) (S.sub m _ (add_mem ψ.2 p.1.2))
    obtain ⟨v, val⟩ := (((Pi.isUnit_iff.1 (W.isUnit_units p.1) j).map (emb _ W.F)).map ev)
    refine ⟨S.π (ψ + p.1), γ⁻¹ • (f * ↑v⁻¹) * W.x (H.hom.exp ρ), mul_mem (B.copy_mem _ _ (mul_mem c ((isSub_field _).2 (val ▸ B.copy_mem _ _
      (by by_cases e : p.1.1 = 0 <;> simp [Compositum.units, e, word]))))) (B.small_mem ⟨_, C.emb_x _ ⟨ρ, low⟩⟩),
        ((map_dvd (MulSemiringAction.toRingHom _ W.F γ⁻¹) (dvd.mul_right ↑v⁻¹)).mul_right (W.x (ψ + p.1))).trans (dvd_of_eq ?_)⟩
    have comm (ψ z) : Commute (W.x ψ) z := (Apart.of_fixed (W.scalars.scalar · ψ)).commute
    rw [sub_mul, show emb _ W.F _ = od (emb _ W.F p.2) * v by simp [val, (commute_evenEmbedding_oddEmbedding ..).eq], v.mul_inv_cancel_right, show od _ = _ from e _ ⟨p, mem, rfl⟩, map_sub, sub_mul]
    refine congrArg₂ _ (by rw [← (comm ..).eq]; simp [term, (A.piece m).x, AddChar.map_add_eq_mul, mul_assoc]) ?_
    rw [S.x_eq, ← eq]; exact (comm ..).symm.left_comm _
  replace ratio {a : Op W.Ω} (m : (⨆ j, (W.𝓚.emb j).range) a.graph) := image_singleton ▸ ratio B.stage {a} (finite_singleton a)
    (forall_eq.2 (le_sup_right (α := SubField _) (by simpa only [gen, iSup_pos] using m)))
  refine image_singleton (f := id) ▸ isRatio_of_generated (A.piece B.stage).chart.variety (.id _) (fun _ => rfl) (S := {a | IsRatio _ {a}}) (fun _ => id) (finite_singleton a)
    (forall_eq.2 (generated_of_field (fun _ => .mem) (field_le (isSub_field _) (union_subset (C.range_le _ (fun a => ratio (upper ((range_graph_iff _).2 ⟨a, rfl⟩))) fun ψ => ?_)
      (iUnion_subset fun i => range_subset_iff.2 fun a => subset_field _ <| ratio (H.transfer (fun _ σ => σ.range ≤ ⨆ j, (W.𝓚.emb j).range) i (le_iSup_of_le _ le_rfl)
        ((range_graph_iff _).2 ⟨a, rfl⟩)))) m)))
  exact (A.piece B.stage).x ⟨_, h.stage.choose_spec.1 ψ⟩ ▸ isRatio_scalar (A.piece B.stage).chart.variety _

end Counted
end FormsAsCovers.Summit
