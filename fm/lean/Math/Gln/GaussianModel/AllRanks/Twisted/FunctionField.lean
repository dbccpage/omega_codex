import Gln.GaussianModel.AllRanks.Twisted.CommonBasis
import Gln.GaussianModel.AllRanks.Theta.RatioDivisor

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function Twisted
open GaussianFoundations.Integers (constants)

variable {k E Ω : Lin} [Tensor k] [Complete k] [Tensor E] [Tensor Ω] {ι : Type} [Finite ι] {δ ε s t : ℝ}

namespace Twisted

theorem Values.exists_lift {I : Type*} {l : Filter I} (x : Values E Ω l) (σ : SitedFieldEmbedding k Ω) (h : ∀ (i) ⦃ι : Type⦄ [Finite ι] (X : E.Sub ι), σ.range (x.val i X)) :
    ∃ y : Values E k l, ∀ {ι : Type} [Finite ι] (i) (X : E.Sub ι), σ (y.val i X) = x.val i X := by
  have this (i : I) : ∃ y : Point E k, ∀ (ι : Type) [Finite ι] (X : E.Sub ι), σ (y X) = x.val i X :=
    ⟨(σ.invOn.toPPoint.comp ((x.val i).toPPoint ⊤) fun _ _ X _ => h i X).total, fun _ _ X => by 
      obtain ⟨Y, e⟩ := σ.range_apply.1 (h i X); change σ (σ.invOn (x.val i X)) = _; simp [← e]⟩
  choose y e using this
  exact ⟨⟨y, fun X Y => (x.inf X Y).congr fun i => by simp only [← σ.dist_eq, σ.map_inf, e], fun f X => (x.map f X).congr fun i => by
    simp only [← σ.dist_eq, σ.map_map, e], fun f X => (x.comap f X).congr fun i => by simp only [← σ.dist_eq, σ.map_comap, e]⟩, fun _ _ => e ..⟩

omit [Complete k] in
theorem exists_hom_eq (σ : SitedFieldEmbedding k Ω) {a : Auto Ω} (h : ∃ X, σ X = a.1.graph) : ∃ b, Auto.hom σ.toHom b = a := by
  obtain ⟨X, e⟩ := h; have i := Auto.graphIso a
  obtain ⟨b, rfl⟩ := Auto.exists_graph (G := X) ⟨σ.eq_iff.1 (by rw [σ.map_map, e, i.source, σ.map_top]), σ.eq_iff.1 (by rw [σ.map_comap, e, i.kernel, σ.map_bot]),
    σ.eq_iff.1 (by rw [σ.map_map, e, i.target, σ.map_top]), σ.eq_iff.1 (by rw [σ.map_comap, e, i.slack, σ.map_bot])⟩
  exact ⟨b, Units.ext (Lin.Map.graph_injective ((Auto.graph_hom ..).trans e))⟩

theorem Presents.copy {F : SubField Ω} {X a} (h : Presents F δ X a) (g) : Presents F δ (perm g X) (Auto.copy g a) := by
  obtain ⟨τ, Q, x, y, z, i, d⟩ := h
  refine ⟨_, perm g Q, copy_mem x g, F.perm_mem g y, by rwa [Ne, ← rk_eq_zero, Emb.rk_eq, rk_eq_zero], by rw [Auto.graph_copy]; exact i.perm g, ?_⟩
  rwa [copy_smul, Auto.graph_copy, ← (perm g).map_pow, ← Hom.map_inf, Emb.dist_eq, Emb.rk_eq]

end Twisted

variable [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {B : Curve Ω G P} {v : B.Var} {x : P} {σ : G → ℝ} {l : ℕ}

theorem Twisted.D_restrict {Q : Type} [MulAction G Q] [Points G Q] (i : Q →[G] P) (h : Injective i) {T U} (m : T ∈ B.frames) (m' : U ∈ B.frames)
    (d : Disjoint T.sites U.sites) (ψ) : (T.restrict i h).D (U.restrict i h) ψ = T.D U ψ := by
  refine le_antisymm (Maass.Values.le_D m m' d (by simpa using (T.restrict i h).D_le (U.restrict i h) ψ) fun η p => ?_)
    ((Frame.le_D ..).2 fun A B b => (Frame.D_le_box _ _ (b.push i h)).trans (by simp [Frame.box]))
  refine (Maass.Values.D_follows (T := T.restrict i h) (T' := U.restrict i h) d ψ p).frequently.mono fun β k =>
    (Points.nonempty G (P := Q)).elim fun x => (Points.unbounded (i x)).mono ?_
  rintro _ ⟨g, rfl⟩; simpa [Frame.mark] using k (g • x)

theorem hasDiv_pow_hom (f : SitedFieldEmbedding E Ω) (a : Auto E) : HasDiv v x σ (matrixClass (Auto.hom f.toHom a) ^ l).graph s δ ↔ HasDiv v x σ (f (matrixClass a ^ l).graph) s δ := by
  obtain ⟨g, e⟩ := InvertibleMatrixClass.exists_graph_emb f (matrixClass a ^ l)
  rw [← InvertibleMatrixClass.emb_matrixClass, ← _root_.map_pow, ← e, hasDiv_perm]

theorem HasDiv.pow_conj {u a w : Auto Ω} (h : HasDiv v x σ (matrixClass a ^ l).graph ε ε) (hu : HasDiv v x 0 u.1.graph s s) (hw : HasDiv v x 0 w.1.graph t t) :
    HasDiv v x σ (matrixClass (u * a * w) ^ l).graph (ε + l * (s + t)) (ε + l * (s + t)) := by
  rw [← one_mul (_ ^ l)] at h ⊢; generalize (1 : InvertibleMatrixClass Ω) = X at h ⊢
  induction l generalizing X with
  | zero => simpa using h
  | succ l ih =>
    have h := ih (X * matrixClass a) (by rwa [mul_assoc, ← pow_succ'])
    obtain ⟨R, c, o₁, o₂, o₃⟩ := Site.exists_large ((eventually_on u.1.graph).and ((eventually_on a.1.graph).and (eventually_on w.1.graph)))
    obtain ⟨b, o, e⟩ := (X * matrixClass (u * a * w) ^ l).exists_off c
    rw [mul_right_comm, ← e, ← matrixClass_mul_of_indep (On.indep_compl o₂ o).symm, hasDiv_mtx_graph_iff] at h
    rw [pow_succ, ← mul_assoc, ← e, ← matrixClass_mul_of_indep (On.indep_compl (Auto.mul_mem (Auto.mul_mem o₁ o₂) o₃) o).symm, hasDiv_mtx_graph_iff, ← mul_assoc,
      ← (Auto.commute (On.indep_compl o₁ o)).left_comm]
    have := (hu.mul h).mul hw; rw [zero_add, add_zero] at this
    exact this.mono (by push_cast; linarith) (by push_cast; linarith)

namespace Theta.Bridge
variable (W : Bridge v v.base) {X : W.L.Sub ι}

omit [IsRich Ω] in
theorem field_j (X : W.L.Sub ι) : v.field (W.j X) := W.field_iff.2 ⟨X, rfl⟩

theorem const_j : v.const (W.j X) ↔ Neutral X := by rw [v.const_iff, W.bdl_iff, W.ht_eq]; rfl

theorem exists_const (f : SitedFieldEmbedding E Ω) (h : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), v.const (f X)) :
    ∃ i : SitedFieldEmbedding E W.L, ∀ {ι : Type} [Finite ι] (X : E.Sub ι), W.j (i X) = f X :=
  W.j.exists_lift f fun _ _ X => W.j.range_apply.2 (W.field_iff.1 (v.const_le (h X)))

instance : Twisted.Tame W.L := by
  obtain ⟨i, e⟩ := W.exists_const v.const.incl v.const.incl_mem
  have := v.rich.isRich_lin
  have eq : i.range = constants W.L := SubField.ext fun ι _ X => by
    refine Iff.trans ?_ W.const_j
    conv_rhs => rw [← v.const.range_incl]
    simp only [SitedFieldEmbedding.range_apply, ← e, W.j.eq_iff]
  have r := eq ▸ i.rich_range
  refine ⟨r, fun X => (r.exchangeable_image_iff W.j).1 (auxiliaryOperator_mono (fun ι _ Y c => ?_) (v.field_le_overfield_const (W.field_j X)))⟩
  obtain ⟨Z, rfl⟩ := W.field_iff.1 (v.const_le c)
  exact ⟨Z, W.const_j.1 c, rfl⟩

omit [IsRich Ω] in
theorem le_ht_add_dist_for_cost {Y} (b : v.Subbundle₃ Y) : cost X ≤ v.ht Y + dist Y (W.j X) := by
  obtain ⟨Z, rfl⟩ := W.field_iff.1 b.1
  exact Twisted.le_add_of_hasSize_for_cost ⟨Z, W.bdl_iff.1 b, (W.ht_eq Z).ge, (W.j.dist_eq ..).ge⟩

omit [IsRich Ω] in
theorem cost_exists_ht_add_dist_eq (X : W.L.Sub ι) : ∃ Y, v.Subbundle₃ Y ∧ v.ht Y + dist Y (W.j X) = cost X :=
  (exists_tiltHt' zero_le_one X).elim fun Z h => ⟨_, W.bdl_iff.2 h.1, by simpa [W.ht_eq, cost] using h.2.2⟩

theorem hasDiv_of_sizeBound_le_for_cost {a : Auto W.L} (h : cost a.1.graph ≤ δ) : HasDiv v v.base 0 (Auto.hom W.j.toHom a).1.graph δ δ := by
  obtain ⟨Z, b, s, d⟩ := hasSize_of_sizeBound_le_for_cost h
  exact (hasDiv_zero W.rational).2 ⟨_, W.bdl_iff.2 b, by rwa [W.ht_eq], by rwa [Auto.graph_hom, Emb.dist_eq]⟩

variable (far : Tendsto (· • v.base) (cocompact G) (far G P))

def values : Twisted.Values W.L Ω (cocompact G) where
  val ξ := (v.val (ξ • v.base)).after W.j fun _ _ => W.field_j
  inf X Y := by simpa [comp_def] using (v.tendsto_val_inf (W.field_j X) (W.field_j Y)).comp far
  map f X := by simpa [comp_def] using (v.tendsto_val_map (W.field_j X) f).comp far
  comap f X := by simpa [comp_def] using (v.tendsto_val_comap (W.field_j X) f).comp far

theorem values_val (ξ) : (W.values far).val ξ X = v.val (ξ • v.base) (W.j X) := rfl

theorem crossed [Points G G] [Waves G] {C : Curve Ω G G} {T c q} (h : Lang v T c q l σ ε) (t : Whole C q.width T) (f : C.IsFull) :
    Crossed (W.values far) C c q fun a => HasDiv v v.base σ (matrixClass (Auto.hom W.j.toHom a) ^ l).graph ε ε := by
  classical
  intro I _ θ Q O cO nQ oQ S₀ δ p
  obtain ⟨S, sub, m₁, m₂, m₃⟩ : ∃ S, S₀ ≤ S ∧ .flat q.ψ ∈ S ∧ .flat q.β ∈ S ∧ ∀ i, q.zeros.turn (θ i) ∈ S ∧ q.cell.turn (θ i) ∈ S :=
    Eventually.exists (f := atTop) (by simp only [eventually_and, eventually_all, eventually_finset_mem_atTop, eventually_ge_atTop, implies_true, and_self])
  obtain ⟨K₀, lang, h⟩ := h I θ S S.finite_toSet m₁ m₂ m₃ _ (half_pos p)
  obtain ⟨R, cR, oR⟩ := exists_sites_finset S K₀
  obtain ⟨g, d⟩ := Site.exists_disjoint cR cO
  choose! K e using fun χ (m : χ ∈ S) => W.field_iff.1 (v.field.perm_mem g (lang.field χ m))
  have off (χ) (m : χ ∈ S) := On.compl (On.image (oR χ m) g) d
  have co {χ Y} (m : χ ∈ S) (b : v.Subbundle₃ Y) : cost (K χ) ≤ v.ht Y + dist Y (K₀ χ) := by simpa [e χ m] using W.le_ht_add_dist_for_cost (X := perm g⁻¹ (K χ)) b
  refine ⟨K, fun χ m => W.j.on_iff.1 (e χ (sub m) ▸ off χ (sub m)), lang.like.mono fun ξ ⟨a, _, k⟩ => ?_, fun ψ m => ?_, fun χ t i m => ?_, ?_⟩
  · obtain ⟨U, u, -, eU⟩ := t.exists_smul_off (A := ∅) f a (by simp) (by simp)
    refine ⟨_, u.move g, fun χ m => ?_⟩
    simpa only [values_val, e χ (sub m), (v.val _).map_perm g (lang.field χ (sub m)), Frame.move_K, Emb.dist_eq, eU] using (k χ (sub m)).trans (half_le_self p.le)
  · obtain ⟨Y, y, k⟩ := lang.flat (sub m); rw [v.const_iff] at y; linarith [co (sub m) y.1, y.2]
  · obtain ⟨Y, y, k, k'⟩ := lang.degree i (sub m); linarith [co (sub m) y]
  obtain ⟨a, fa, pr, div⟩ := h ((Q.image W.j.toEmb).image (perm g⁻¹)) (fun i => v.const.perm_mem _ (W.const_j.2 (nQ i)))
    fun χ m => by simpa using Partition.off_copy ((oQ.emb W.j).off (off χ m)) g⁻¹
  obtain ⟨τ, N, cτ, cN, z, i, near⟩ := (pr.mono (half_le_self p.le)).copy g
  obtain ⟨b, eb⟩ := exists_hom_eq W.j (W.field_iff.1 (copy_mem fa g))
  obtain ⟨τ, rfl⟩ := exists_hom_eq W.j (W.field_iff.1 (v.const_le cτ))
  obtain ⟨N, rfl⟩ := W.field_iff.1 (v.const_le cN)
  rw [← eb, Auto.graph_hom] at i near; rw [Auto.graph_hom] at cτ
  refine ⟨b, by simpa only [eb, matrixClass_copy] using div, τ, N, W.const_j.1 cτ, W.const_j.1 cN, fun e => z (by simp [e]), i.imp fun _ => .imp W.j.on_iff.1 W.j.on_iff.1, ?_⟩
  rw [← W.j.dist_eq, ← W.j.rk_eq, Auto.hom_smul, Hom.map_inf, W.j.map_pow]; convert near using 3
  simp [Partition.mix, Quad.cross, map_cross, e, m₁, m₂, m₃]

end Theta.Bridge
end Grand
