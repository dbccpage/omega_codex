import Gln.GaussianModel.AllRanks.Values.Flows
import Gln.GaussianModel.AllRanks.Values.JetAction
import Gln.GaussianModel.AllRanks.Weight.Sections.Resultant

noncomputable section

namespace Grand.Value
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology HaarGroup

variable {Ω Ω' L : Lin} {N K K' B : Ω.Sub Unit} {s δ : ℝ}

def quotient (N K K' B : Ω.Sub Unit) : Ω.Sub (Unit ⊕ Unit) := (link N K' K).relComp (link B K K') ⊔ link ⊥ N N

theorem map_quotient {Q : Class Ω} (φ : PHom Q Ω') (n : Q N) (k : Q K) (k' : Q K') (b : Q B) :
    Q (quotient N K K' B) ∧ φ (quotient N K K' B) = quotient (φ N) (φ K) (φ K') (φ B) := by
  have e {X Y Z : Ω.Sub Unit} (x : Q X) (y : Q Y) (z : Q Z) : φ (link X Y Z) = link (φ X) (φ Y) (φ Z) := by
    rw [link, φ.map_inf (Q.prod y z) (Q.comap x), φ.map_prod y z, φ.map_comap _ x, link]
  have m := Q.relComp (link_mem n k' k) (link_mem b k k')
  refine ⟨Q.sup m (link_mem Q.bot n n), ?_⟩
  rw [quotient, φ.map_sup m (link_mem Q.bot n n), φ.map_relComp (link_mem n k' k) (link_mem b k k'), e n k' k, e b k k', e Q.bot n n, φ.map_bot, quotient]

theorem exists_quotient (a : IsCompl K N) (a' : IsCompl K' N) (b : IsCompl K B) (b' : IsCompl K' B) : ∃ q : Auto Ω, q.1.graph = quotient N K K' B := by
  have h := Theta.graphIso_comp (graphIso_link a'.inf_eq_bot a.inf_eq_bot (a'.sup_eq_top.trans a.sup_eq_top.symm))
    (graphIso_link b.inf_eq_bot b'.inf_eq_bot (b.sup_eq_top.trans b'.sup_eq_top.symm))
  unfold quotient
  generalize (link N K' K).relComp (link B K K') = R at h
  have rel {x y} : (R ⊔ link ⊥ N N).Rel x y ↔ ∃ z ∈ N, R.Rel (x - z) (y - z) := Lin.Sub.mem_sup.trans <| by
    refine ⟨fun ⟨u, m, w, n, e⟩ => ?_, fun ⟨z, n, r⟩ => ⟨_, r, Sum.elim z z, rel_link.2 (by simpa), by ext (_ | _) <;> simp⟩⟩
    rw [← Sum.elim_comp_inl_inr w] at n e
    obtain ⟨⟨n, -⟩, z⟩ := rel_link.1 n
    rw [← sub_eq_zero.1 z] at e
    exact ⟨_, n, by rw [eq_sub_of_add_eq e, ← Sum.elim_sub_sub] at m; exact m⟩
  have split (x) := Lin.Sub.mem_sup.1 (a.sup_eq_top.ge (show x ∈ (⊤ : Ω.Sub Unit) from trivial))
  have zero {z} (k : 0 - z ∈ K) (n : z ∈ N) : z = 0 := Lin.Sub.mem_bot.1 (a.inf_eq_bot ▸ Lin.Sub.mem_inf.2 ⟨by simpa using k, n⟩)
  refine Auto.exists_graph ⟨top_unique fun x _ => ?_, bot_unique fun x m => ?_, top_unique fun x _ => ?_, bot_unique fun x m => ?_⟩
  · obtain ⟨x, k, z, n, rfl⟩ := split x
    obtain ⟨y, r⟩ := h.mem_source.1 k
    exact mem_map_fst.2 ⟨y + z, rel.2 ⟨z, n, by simpa⟩⟩
  · obtain ⟨z, n, r⟩ := rel.1 (mem_comap_inl.1 m)
    exact h.mem_kernel.2 (by simpa [zero (h.mem_target.2 ⟨_, r⟩) n] using r)
  · obtain ⟨x, k, z, n, rfl⟩ := split x
    obtain ⟨y, r⟩ := h.mem_target.1 k
    exact mem_map_snd.2 ⟨y + z, rel.2 ⟨z, n, by simpa⟩⟩
  · obtain ⟨z, n, r⟩ := rel.1 (mem_comap_inr.1 m)
    exact h.mem_slack.2 (by simpa [zero (h.mem_source.2 ⟨_, r⟩) n] using r)

variable [Tensor Ω] [Complete Ω] [IsRich Ω] [World L] {n : ℕ} {P β : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Curve Ω (FarGroup n) P}
  {v : C.Var}

theorem size_quotient {H : General v L} (n : H.Size N 0 0) (k : H.Size K s δ) (k' : H.Size K' s δ) (b : H.Size B s δ) :
    H.Size (quotient N K K' B) (5 * s) (5 * δ) :=
  ((((k'.prod k).inf (n.comap _)).relComp ((k.prod k').inf (b.comap _))).sup ((n.prod n).inf (.comap (.neutral v.const.bot (by simp)) _))).mono
    (by linarith) (by linarith)

variable [NeZero n] [C.IsLine] [Finite β] {φ : Base.Flow v} {ψ ψ' γ σ σ' : Profile (FarGroup n)} {l : Filter (Frame Ω (FarGroup n) P)} {h : β → Lens φ} {c : β → ℝ}

theorem Rational.exists_function (r : Rational φ l) (b : ∀ i, (h i).IsBase (c i) l id) (m : ψ ∈ smooth n) (m' : ψ' ∈ smooth n) (m'' : γ ∈ smooth n)
    (one : ψ.mass = 1) (one' : ψ'.mass = 1) (one'' : γ.mass = 1) (d : Disjoint ψ ψ') (e : ∀ g, ∫ u, (ψ (u * g) - ψ' (u * g)) * γ u = σ g - σ' g) :
    ∃ s : β → ℝ, ∀ δ > 0, ∃ F : Auto Ω, v.field F.1.graph ∧ HasDiv v v.base (⇑σ - ⇑σ') F.1.graph δ δ ∧ ∀ i, (h i).height.Size ((h i).hom.emb F.1.graph) (s i) δ := by
  choose s s0 z using fun i => r.size_K (b i) two_pos m
  choose s' s0' z' using fun i => r.size_K (b i) two_pos m'
  choose s'' s0'' z'' using fun i => r.size_K (b i) two_pos m''
  refine ⟨fun i => 10 * (s i + s' i + s'' i), fun δ p => ?_⟩
  obtain ⟨k, k0, div⟩ := ((eventually_gt_atTop 0).and (hasDiv_quotient v.rational_base γ (one.trans one'.symm) (half_pos p))).exists
  have t : (0 : ℝ) < 2 / k := by positivity
  have η : 0 < δ / 5 / k := by positivity
  have := r.neBot
  obtain ⟨T, ⟨mem, full⟩, z⟩ := ((r.full_flow two_pos).and (eventually_all.2 fun i => (z i _ t _ η).and ((z' i _ t _ η).and (z'' i _ t _ η)))).exists
  have u : (ψ.about v.base).mass = 1 := by simpa
  have u' : (ψ'.about v.base).mass = 1 := by simpa
  obtain ⟨N, neutral, i⟩ := φ.rich.exists_common_compl (Y := fun b => T.K ((cond b ψ ψ').about v.base)) (fun _ => φ.le_old (mem.2 _))
    (by simp [full.rk_K u, full.rk_K u'])
  obtain ⟨q, graph⟩ := exists_quotient (i true) (i false) (full.isCompl u (by simpa) (v.disjoint_about (v.rational_base.div ψ) γ).symm)
    (full.isCompl u' (by simpa) (v.disjoint_about (v.rational_base.div ψ') γ).symm)
  have map {Ω' : Lin} (f : PHom v.field.toClass Ω') := graph ▸ map_quotient f (v.const_le (φ.le_const neutral)) (v.const_le (mem.2 ψ)) (v.const_le (mem.2 ψ'))
    (v.field_K mem γ)
  have f := InvertibleMatrixClass.over_matrixClass_iff.2 (map (φ.emb 1).toPHom).1
  replace div := div T mem (by norm_num [one, one'', full.width]) rfl rfl (full.isCompl u u' (Jets.disjoint_of_free (C.smul_injective _) d)).sup_eq_top
    (φ.le_const neutral) (i true) (i false) graph
  refine ⟨Auto.map (φ.emb (2 / k)).toPHom (matrixClass q ^ k).rep, ?_⟩
  rw [Auto.graph_map _ (f.pow k)]
  refine ⟨(φ.hom t).field (f.pow k), ?_, fun i => ?_⟩
  · have pos : 0 ≤ (k : ℝ) / 2 := by positivity
    convert (HasDiv.hom (ψ := (k / 2 : ℝ) • σ) (ψ' := (k / 2 : ℝ) • σ') (s := δ / 2 * k) (δ := 0) (by convert div; simp [e, full.unit, pos]; ring) (r.pointed t)
      (f.pow k)).mono le_rfl p.le using 1
    · ext; simp [pos]; field_simp
    · rfl
    · rw [Level.scale_ofEquiv _ _ _ (.id _)]; field_simp
  let ρ := (h i).hom.emb.comp (φ.emb (2 / k)) fun _ _ _ => (φ.hom t).field
  have const {X : Ω.Sub Unit} (c : v.const X) : (h i).var.const (ρ X) := (h i).hom.const (φ.const t c)
  have := s0 i; have := s0' i; have := s0'' i
  have size : (h i).height.sizes ((matrixClass q).map ρ) (5 * (2 / k * (s i + s' i + s'' i))) (5 * (δ / 5 / k)) := by
    rw [InvertibleMatrixClass.map_matrixClass ρ (map ρ.toPHom).1, General.sizes_mtx_iff_size_graph, Auto.graph_map _ (map ρ.toPHom).1, (map ρ.toPHom).2]
    refine size_quotient (.neutral (const (φ.le_const neutral)) ((h i).neutral (by rwa [← φ.emb_neutral t neutral] at neutral)))
      ((General.size_const (const (mem.2 ψ)) (z i).1.1).mono ?_ le_rfl) ((General.size_const (const (mem.2 ψ')) (z i).2.1.1).mono ?_ le_rfl) ((z i).2.2.2.mono ?_ le_rfl) <;>
      exact mul_le_mul_of_nonneg_left (by linarith) t.le
  obtain ⟨g, e⟩ := InvertibleMatrixClass.exists_graph_map ρ (f.pow k)
  refine (General.size_perm (X := ρ (matrixClass q ^ k).graph) g).1 ?_
  rw [e, InvertibleMatrixClass.map_pow ρ f]
  exact (h i).height.sizes.mono (sizes_pow size k) (le_of_eq (by field_simp; ring)) (le_of_eq (by field_simp))

end Grand.Value
