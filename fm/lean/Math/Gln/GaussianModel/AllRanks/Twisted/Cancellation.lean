import Gln.GaussianModel.AllRanks.Twisted.Basic
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {Ω : Lin} [Tensor Ω] {ι α β : Type} [Finite ι] [Finite α] [Finite β] {k : SubField Ω} {S R A : Set Site} {N : Ω.Sub Unit} {X : Ω.Sub ι} {δ : ℝ}

theorem exists_sites (X : Ω.Sub ι) : ∃ R : Set Site, R.Countable ∧ On R X := (Sited.exists_fixed X).imp fun R h => ⟨h.1, R, le_rfl, h⟩

theorem exists_sites_in (o : On S X) : ∃ R ⊆ S, R.Countable ∧ On R X := Exists.imp (fun R h => ⟨h.1, h.2.1, R, le_rfl, h.2⟩) o

theorem apply_mem_of_indep {f : Ω.Map α β} (i : Indep X f.graph) {v : ι → α → Ω.M} (h : ∀ a, (v · a) ∈ X) (b) : (fun i => f (v i) b) ∈ X := by
  obtain ⟨w, t, e⟩ := mem_map.1 ((tens_map i .fst).le (a := _) (show (fun p => v p.1 p.2) ∈ _ by simpa))
  simp only [mem_tens, Lin.Map.mem_graph] at t
  replace e (k) : v k = fun u => w (k, .inl u) := funext fun u => by simpa using (congrFun e (k, u)).symm
  simpa only [e, t.2] using t.1 (.inr b)

variable (c : Cancel S ⊥ N)

theorem injective_cancel : Function.Injective c.ψ := (Lin.Map.injective_iff _).2 (by simpa using c.injective)

theorem range_cancel : c.ψ.range = (N ⊓ c.Q).pow _ := by simpa using c.range

theorem exists_down {p : Auto Ω} (o : On c.newᶜ p.1.graph) (e : p • N = N) :
    ∃ τ : Auto Ω, τ.1.graph = c.down p.1.graph ∧ ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), τ • c.down X = c.down (p • X) := by
  have r {x y} : (c.down p.1.graph).Rel x y ↔ p • c.ψ x = c.ψ y := by
    simp only [Lin.Sub.Rel, c.mem_down, pow_bot, sup_bot_eq, Lin.Map.mem_graph, Auto.apply_eq, funext_iff, Unique.forall_iff]; rfl
  have f : p • c.ψ.range = c.ψ.range := by rw [range_cancel, Auto.smul_pow, Auto.smul_inf, e, Auto.smul_of_off o c.on_Q]
  have z {x} := map_eq_zero_iff c.ψ (injective_cancel c) (x := x)
  obtain ⟨τ, t⟩ := Auto.exists_graph (G := c.down p.1.graph) ⟨top_unique fun x _ => mem_map_fst.2 (by
      simpa [r, eq_comm] using f.le (show p • c.ψ x ∈ _ by simp)), by ext; rw [mem_comap_inl, r]; simp [smul_eq_zero_iff_eq, z],
    top_unique fun y _ => mem_map_snd.2 (by simpa [r, eq_inv_smul_iff] using f.ge (show c.ψ y ∈ _ by simp)), by ext; rw [mem_comap_inr, r, eq_comm]; simp [z]⟩
  refine ⟨τ, t, fun X => Lin.Sub.ext fun y => ?_⟩
  have (m : Ω.M) : c.ψ (fun _ => τ⁻¹ • m) = p⁻¹ • c.ψ fun _ => m :=
    eq_inv_smul_iff.2 (r.1 (t ▸ Lin.Map.rel_graph.2 (funext fun _ => smul_inv_smul τ m)))
  simp only [Auto.mem_smul, c.mem_down, pow_bot, sup_bot_eq, Pi.smul_apply, this]; rfl

variable [Complete Ω]

theorem exists_up (r : k.Rich) (m : c.In k.toClass) (cR : R.Countable) (d : Disjoint R c.new) (oN : On R N) (cA : A.Countable) :
    ∃ (u : Auto Ω) (Q : Ω.Sub Unit), k u.1.graph ∧ k Q ∧ rk Q = rk N ∧ On Aᶜ Q ∧
      ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, On R X → u • (c.down X ⊓ Q.pow ι) = X ⊓ N.pow ι := by
  obtain ⟨T, cT, oT⟩ := exists_sites c.ψ.graph
  obtain ⟨Q, q, oQ, e, -⟩ := exists_rk_near r (Class.bot _) (rk_nonneg N) (rk_le_one N) (((cA.union cR).union cT).union c.countable) (Class.bot _)
  have := c.on_Q
  have mM : k ((c.Q ⊓ Q).pow (Fin c.n)) := Class.pow _ (Class.inf _ m.2 q)
  obtain ⟨f, mf, of, inj⟩ : ∃ f : Ω.Map (Fin c.n) Unit, k f.graph ∧ On Rᶜ f.graph ∧ (c.Q ⊓ Q).pow _ ⊓ f.ker = ⊥ := by
    obtain ⟨f, mf, -, h⟩ := r.exists_general_map (α := Unit) (F := (⊤ : Ω.Sub Unit)) (fun _ => le_baseConstantPart mM) (Class.top _)
    obtain ⟨g, a, b⟩ := exists_perm_off cR (X := (c.Q ⊓ Q).pow (Fin c.n)) (by sites) f.graph
    have one : rk ((c.Q ⊓ Q).pow (Fin c.n)) = 1 := by rw [rk_pow, Indep.rk_inf (by sites), e]; simpa [mul_assoc] using c.scale
    have := f.rk_exact ((c.Q ⊓ Q).pow _)
    simp only [h (), one, rk_top, Nat.card_unique, Nat.cast_one, min_self, add_eq_right, rk_eq_zero] at this
    exact ⟨(perm g).onMap f, by rw [← Hom.map_graph]; exact k.perm_mem g mf, by rwa [← Hom.map_graph],
      by simpa only [Hom.map_inf, a, Hom.map_preimage, Lax.map_bot] using congrArg (perm g ·) this⟩
  obtain ⟨u, mu, -, l⟩ := exists_extends (R := (f.comp c.ψ).graph ⊓ Q.comap .fst) r (Class.inf _ (Class.HasMap.comp mf m.1) (Class.comap _ q))
    Set.countable_empty (by simp)
  replace l : (f.comp c.ψ).graph ⊓ Q.comap .fst ≤ u.1.graph := by
    refine excess_eq_zero₂.1 (le_antisymm (l.trans (add_nonpos (rk_eq_zero.2 (bot_unique fun x h => ?_)).le (rk_eq_zero.2 (bot_unique fun x h => by
      rw [mem_comap_inr] at h; simpa [eq_comm] using h)).le)) (exc_nonneg ..))
    simp only [mem_comap_inl, rel_inf, Lin.Map.rel_graph, rel_comap_fst] at h
    refine (map_eq_zero_iff c.ψ (injective_cancel c)).1 (inj.le (a := _) ⟨mem_pow.2 fun a => ⟨?_, ?_⟩, Lin.Map.mem_preimage.2 h.1⟩)
    · exact (mem_pow.1 ((range_cancel c).le (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)) a).2
    · exact apply_mem_of_indep (X := Q) (f := c.ψ) (by sites) (v := fun _ => x) (fun _ => h.2) a
  refine ⟨u, Q, mu, q, e, by sites, fun {ι} _ X x => eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun y h => Lin.Map.mem_preimage.2 ?_) (le_of_eq ?_)⟩
  · have s := c.mem_down.1 ((c.down_inf_source X).ge h.1)
    simp only [pow_bot, sup_bot_eq] at s
    convert apply_mem_of_indep (f := f) (by sites) s () using 2 with i
    exact congrFun (Lin.Map.rel_graph.1 (rel_le_iff.1 l (fun _ => y i) _ (rel_inf.2 ⟨Lin.Map.rel_graph.2 rfl, rel_comap_fst.2 (mem_pow.1 h.2 i)⟩))) ()
  · have : On (R ∪ T ∪ c.new) (c.down X) := Cancel.In.down ⟨by sites, by sites⟩ (Class.bot _) (by sites)
    have p := c.pos
    rw [Auto.rk_smul, rk_inf_pow (X := c.down X) (On.indep this oQ (by sites)), c.rk_down (by sites), e]
    simp only [pow_bot, excess_bot₂, rk_bot, sub_zero] at p ⊢; field_simp

theorem Presents.of_down (r : k.Rich) (m : c.In k.toClass) {R : Ω.Sub (Unit ⊕ Unit)} {a : Auto Ω} (l : R ≤ N.pow _) (o : On c.newᶜ R)
    (h : dist (c.down R) a.1.graph ≤ δ) : Presents k δ R a := by
  obtain ⟨T, s, cT, oT⟩ := exists_sites_in o
  obtain ⟨T', s', cT', oT'⟩ := exists_sites_in (c.off_new c.on_top)
  obtain ⟨A, cA, oA⟩ := exists_sites a.1.graph
  obtain ⟨A', cA', oA'⟩ := exists_sites (c.down R)
  obtain ⟨u, Q, mu, q, e, oQ, f⟩ := exists_up c r m (cT.union cT') (by sites) (On.inr oT') (cA.union cA')
  have i := On.indep_compl (On.inl oA) oQ
  refine ⟨u⁻¹, Q, Auto.inv_mem mu, q, fun z => by simpa [← e, z] using c.pos, i, ?_⟩
  rw [← inf_eq_left.2 l, ← f (On.inl oT), inv_smul_smul, dist_inf_pow (On.indep_compl (On.inr oA') oQ) i]
  exact mul_le_mul_of_nonneg_right h (rk_nonneg _)

end Grand.Twisted
