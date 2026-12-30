import Gln.GaussianModel.AllRanks.Theta.DivisorProperties
import Gln.GaussianModel.MaassForms.RichFields.CancellationPoints
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Theta
variable {Ω Ω' : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

noncomputable def link (K X Y : Ω.Sub ι) : Ω.Sub (ι ⊕ ι) := X.prod Y ⊓ K.comap (.fst - .snd)

section
variable {K X Y : Ω.Sub ι}

@[simp] theorem rel_link {x y} : (link K X Y).Rel x y ↔ (x ∈ X ∧ y ∈ Y) ∧ x - y ∈ K := by simp [link, Lin.Sub.Rel]

theorem link_mem {Q : Class Ω} (k : Q K) (x : Q X) (y : Q Y) : Q (link K X Y) := by unfold link; in_class

theorem graphIso_link (x : X ⊓ K = ⊥) (y : Y ⊓ K = ⊥) (e : X ⊔ K = Y ⊔ K) : GraphIso (link K X Y) ⊥ X ⊥ Y where
  source := Lin.Sub.ext fun a => by
    refine mem_map_fst.trans ⟨fun ⟨_, h⟩ => (rel_link.1 h).1.1, fun m => ?_⟩
    obtain ⟨b, n, c, k, rfl⟩ := Lin.Sub.mem_sup.1 (e.le (le_sup_left (a := X) m))
    exact ⟨b, by simp [m, n, k]⟩
  target := Lin.Sub.ext fun a => by
    refine mem_map_snd.trans ⟨fun ⟨_, h⟩ => (rel_link.1 h).1.2, fun m => ?_⟩
    obtain ⟨b, n, c, k, rfl⟩ := Lin.Sub.mem_sup.1 (e.ge (le_sup_left (a := Y) m))
    exact ⟨b, by simp [m, n, k]⟩
  kernel := by rw [← x]; ext; rw [mem_comap_inl]; simp
  slack := by rw [← y]; ext; rw [mem_comap_inr]; simp

theorem Theta.graphIso_comp {R : Ω.Sub (ι ⊕ κ)} {S : Ω.Sub (κ ⊕ μ)} {X' X Y' Y Z' Z} (k : GraphIso S Y' Y Z' Z) (h : GraphIso R X' X Y' Y) :
    GraphIso (S.relComp R) X' X Z' Z where
  source := by rw [← relPreimage_top, relPreimage_relComp, relPreimage_top, k.source, ← relImage_relSymm, h.symm.relImage_source]
  kernel := by rw [← relPreimage_bot, relPreimage_relComp, relPreimage_bot, k.kernel, ← relImage_relSymm, h.symm.relImage_kernel]
  target := by rw [← relImage_top, relImage_relComp, relImage_top, h.target, k.relImage_source]
  slack := by rw [← relImage_bot, relImage_relComp, relImage_bot, h.slack, k.relImage_kernel]

theorem Theta.graphIso_le {R : Ω.Sub (ι ⊕ κ)} {X' X Y' Y} (h : GraphIso R X' X Y' Y) : R ≤ X.prod Y :=
  le_inf (Lin.Sub.map_le_iff.1 h.source.le) (Lin.Sub.map_le_iff.1 h.target.le)

theorem Theta.graphIso_le_pow {R : Ω.Sub (Unit ⊕ Unit)} {E} (h : GraphIso R ⊥ E ⊥ E) : R ≤ E.pow _ :=
  (graphIso_le h).trans fun x m => mem_pow.2 (Sum.rec (fun _ => (Lin.Sub.mem_prod.1 m).1) fun _ => (Lin.Sub.mem_prod.1 m).2)

theorem Theta.rk_graphIso [Ranked Ω] {R : Ω.Sub (ι ⊕ κ)} {X' X Y} (h : GraphIso R X' X ⊥ Y) : rk R = rk X := by
  rw [← rk_map_fst_add R, h.source, h.slack, rk_bot, add_zero]

end

variable [Tensor Ω]

theorem Theta.graphIso_down {R : Ω.Sub (Unit ⊕ Unit)} {E S} (h : GraphIso R ⊥ E ⊥ E) (c : Cancel S ⊥ E) (o : On c.newᶜ R) :
    GraphIso (c.down R) ⊥ ⊤ ⊥ ⊤ where
  source := by rw [← c.down_map o (graphIso_le_pow h), h.source]; simpa only [pow_unit] using c.down_source (κ := Unit)
  target := by rw [← c.down_map o (graphIso_le_pow h), h.target]; simpa only [pow_unit] using c.down_source (κ := Unit)
  kernel := by rw [← c.down_comap (by simp), h.kernel, c.down_bot]
  slack := by rw [← c.down_comap (by simp), h.slack, c.down_bot]

variable {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P] {T : Frame Ω G P} {A E E' : Divisor G P}

theorem graphIso_link_K (d : Disjoint E A) (d' : Disjoint E' A) (w : E.mass + A.mass = T.width) (w' : E'.mass + A.mass = T.width) :
    GraphIso (link (T.K A) (T.K E) (T.K E')) ⊥ (T.K E) ⊥ (T.K E') := by
  have k {E : Divisor G P} (d : Disjoint E A) (w : E.mass + A.mass = T.width) : T.K E ⊓ T.K A = ⊥ ∧ T.K E ⊔ T.K A = T.K 0 :=
    ⟨by rw [← T.K_add d, T.K_eq_bot]; simp [w], by rw [← T.K_inf (by simp [Divisor.sup_eq_add d, w]), d.eq_bot]; rfl⟩
  exact graphIso_link (k d w).1 (k d' w').1 ((k d w).2.trans (k d' w').2.symm)

variable [Complete Ω] [IsRich Ω] {C : Curve Ω G P} {v : C.Var} {x₀ : P} {x₁ : P'} {ψ ψ' : Profile G} {σ : G → ℝ} {s δ ε : ℝ}

theorem hasDiv_link (r₀ : v.Rational x₀) (e : ψ.mass = ψ'.mass) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ T ∈ v.frames, ψ.mass + α.mass = T.width →
    HasDiv v x₀ (⇑ψ - ⇑ψ') (link (T.K (α.about v.pt)) (T.K (ψ.about x₀)) (T.K (ψ'.about x₀))) (T.unit * α.mass * ε) (T.unit * α.mass * ε) := by
  set E := ψ.about x₀
  set E' := ψ'.about x₀
  have e₁ : E.mass = ψ.mass := by simp [E]
  have e₂ : E'.mass = ψ.mass := by simp [E', e]
  filter_upwards [C.excess_move_zeros_le (.of_finite (Set.toFinite {E, E'})) (2 * ψ.mass + 2) p, tendsto_mass_thin.eventually_le_const one_pos]
    with α h le T m w
  obtain ⟨U, n, u, j⟩ := v.exists_frame (ψ.mass + 1) T.countable
  have o (A) : On U.sitesᶜ (T.K A) := On.mono (T.on_K A) j.symm.subset_compl_right
  have c (φ : Profile G) : v.dom U (T.K (φ.about x₀)) := ⟨v.const_le (r₀ T m φ), o _⟩
  have k : v.dom U (T.K (α.about v.pt)) := ⟨v.field_K m α, o _⟩
  have g := rk_graphIso (graphIso_link_K (T := T) (v.disjoint_about (r₀.div ψ) α).symm
    (v.disjoint_about (r₀.div ψ') α).symm (by simpa) (by simpa [← e]))
  have r (A : Divisor G P) (a : A.mass = ψ.mass) : rk (T.K A) = T.unit * α.mass ∧ rk (U.K A) = U.unit := by simp [Frame.rk_K, ← w, u, a]
  have := hasDiv_of_sections (s := T.unit * α.mass * ε) r₀ e n (link_mem k (c ψ) (c ψ')) (by simp [u])
  simp only [u, add_sub_cancel_left, div_one, one_mul, g, pow_unit] at this
  refine this ?_
  let X := T.K E ⊓ U.K E'
  let Y := T.K E' ⊓ U.K E
  have x : rk X = T.unit * α.mass * U.unit := by rw [(Frames.indep_K j.symm _ _).rk_inf, (r _ e₁).1, (r _ e₂).2]
  replace h := h T m.1 U n.1 j.symm (by linarith) E (by simp) E' (by simp) E' (by simp) E (by simp) (add_comm ..).le α.mass (by simp)
    (by linarith) (by linarith)
  rw [excess_eq_rank_sub_rank_inf₂] at h
  calc _ ≤ rk (X ⊓ (Y ⊔ T.D U α)) := by rw [(r _ e₁).1]; linarith
    _ ≤ rk ((link (T.D U α) X Y).map .fst) := rk_mono fun a ⟨i, i'⟩ => by
      obtain ⟨b, n, c, k, rfl⟩ := Lin.Sub.mem_sup.1 i'
      exact mem_map_fst.2 ⟨b, rel_link.2 ⟨⟨i, n⟩, by simpa⟩⟩
    _ ≤ _ := (rk_map_le ..).trans <| rk_mono fun a i => by
      rw [link, v.Γ_inf n ((v.dom U).prod (c ψ) (c ψ')) ((v.dom U).comap k), v.Γ_prod n (c ψ) (c ψ'), v.Γ_comap n k, v.Γ_K n m j,
        v.Γ_const n (r₀ T m ψ) (o _), v.Γ_const n (r₀ T m ψ') (o _)]
      simp only [link, X, Y, mem_inf, Lin.Sub.mem_prod, pow_unit] at i ⊢
      have h₁ := U.K_le _ i.1.1.2; have h₂ := U.K_le _ i.1.2.2
      exact ⟨⟨⟨⟨i.1.1.1, h₁⟩, i.1.2.1, h₂⟩, i.2, mem_pow.2 (Sum.rec (fun _ => h₁) fun _ => h₂)⟩, i.1.1.2, i.1.2.2⟩

theorem exists_hasDiv (r₀ : v.Rational x₀) (e : ψ.mass = ψ'.mass) (p : 0 < ε) : ∃ F : Auto Ω, v.field F.1.graph ∧ HasDiv v x₀ (⇑ψ - ⇑ψ') F.1.graph ε ε := by
  obtain ⟨α, h, q⟩ := ((hasDiv_link r₀ e p).and thin_mass_pos).exists
  obtain ⟨T, m, w, -⟩ := v.exists_frame (ψ.mass + α.mass) Set.countable_empty
  have r : rk (T.K (ψ.about x₀)) = T.unit * α.mass := by simp [T.rk_K, w]
  have u := mul_pos T.unit_pos q
  obtain ⟨S, s, g⟩ := v.rich.exists_graphIso v.const.bot (r₀ T m ψ') v.const.bot (r₀ T m ψ) bot_le bot_le (by simp [T.rk_K, e])
  replace g := graphIso_comp g (graphIso_link_K (v.disjoint_about (r₀.div ψ) α).symm
    (v.disjoint_about (r₀.div ψ') α).symm (by simp [w]) (by simp [w, e]))
  replace h := (HasDiv.of_const r₀ s).relComp (h T m w.symm)
  have f := v.field.relComp (v.const_le s) (link_mem (v.field_K m α) (v.const_le (r₀ T m ψ)) (v.const_le (r₀ T m ψ')))
  generalize S.relComp (link (ι := Unit) _ _ _) = R at g h f
  obtain ⟨A, a, o⟩ := Site.exists_large (eventually_on R)
  obtain ⟨c, i, j⟩ := v.rich.exists_cancel (E' := ⊥) (Class.bot _) (r₀ T m ψ) (bot_le.lt_of_ne fun e => by rw [← e, rk_bot] at r; linarith) T.countable
    (Class.bot _) (T.on_K _) a
  replace o := On.mono o j.symm.subset_compl_right
  obtain ⟨F, x⟩ := Auto.exists_graph (graphIso_down g c o)
  exact ⟨F, x ▸ (i.mono (P' := v.field.toClass) v.const_le).down v.field.bot f, by simpa [x, r, u.ne'] using h.down c i o⟩

theorem exists_hasDivisor (r₀ : v.Rational x₀) (e : ψ.mass = ψ'.mass) :
    ∃ F : ℕ → Auto Ω, (∀ j, v.field (F j).1.graph) ∧ HasDivisor v x₀ (⇑ψ - ⇑ψ') atTop F := by
  choose F f h using fun j : ℕ => exists_hasDiv r₀ e (Nat.one_div_pos_of_nat (n := j))
  exact ⟨F, f, fun ε p => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).mono fun j l => ⟨f j, (h j).mono l l⟩⟩

variable [Tensor Ω'] [Complete Ω'] [IsRich Ω'] [MulAction G P'] [Points G P'] {C' : Curve Ω' G P'} {v' : C'.Var} {ρ : v.Hom v' (.refl G)}

theorem exists_bdl_ht_add_dist_lt_of_hom {R : Ω.Sub ι} {X : Ω'.Sub ι} (r : v.field R) (x : v'.Subbundle₃ X) (h : v'.ht X + dist X (ρ.emb R) < ε) :
    ∃ B, v.Subbundle₃ B ∧ v.ht B + dist B R < ε := by
  by_contra! n
  have := ρ.tilt_le (κ := Unit) (R := fun _ => R) (a := fun _ => 2) (w := 1) (m := rk R - ε) (fun _ => r) (fun _ => zero_le_two)
    (fun B b => by have := n B b; rw [dist_eq_two_mul_excess] at this; rw [Fintype.sum_unique]; linarith) x
  rw [Fintype.sum_unique] at this
  rw [dist_eq_two_mul_excess, ρ.emb.rk_eq r] at h; linarith

theorem HasDiv.of_hom {R : Ω.Sub (Unit ⊕ Unit)} (h : HasDiv v' x₁ σ (ρ.emb R) s δ) (r₀ : v.Rational x₀) (k : ρ.Takes x₀ x₁) (r : v.field R) (l : s + δ < ε) :
    HasDiv v x₀ σ R ε ε := by
  obtain ⟨ψ, ψ', rfl, e⟩ := h.exists_profiles
  obtain ⟨η, p, rfl⟩ : ∃ η > 0, s + δ + 3 * η + η = ε := ⟨(ε - s - δ) / 4, by linarith, by ring⟩
  obtain ⟨F, f, d⟩ := exists_hasDiv r₀ e p
  have := (d.inv.hom_refl k (Auto.inv_mem f)).relComp h
  rw [neg_add_cancel, ← ρ.emb.map_relComp (Auto.inv_mem f) r, hasDiv_zero k.rational] at this
  obtain ⟨X, x, h₁, h₂⟩ := this
  obtain ⟨B, b, h⟩ := exists_bdl_ht_add_dist_lt_of_hom (ρ := ρ) (ε := s + δ + 3 * η) (v.field.relComp (Auto.inv_mem f) r) x (by linarith)
  have := d.relComp ((hasDiv_zero r₀).2 ⟨B, b, (le_add_of_nonneg_right dist_nonneg).trans h.le, (le_add_of_nonneg_left (v.ht_nonneg b)).trans h.le⟩)
  rwa [← relComp_assoc, ← Auto.graph_mul, mul_inv_cancel, show (1 : Auto Ω).1.graph.relComp R = R from rel_ext (by simp), add_zero, add_comm η] at this

end Grand
