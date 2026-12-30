import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.LocalSkoda
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.ClearedRules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Retraction

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Diagonal.Seeds Model.Over

variable {P ι E : Type} [Divisors P] [Fintype ι] {d n : ℕ} {X : Summit.Model P d} {D : P → ℝ}

theorem monomial_mem (φ : X.E n) : X.self.embed ((X.chart n).x φ) ∈ Diagonal.secs X (X.val n · φ) :=
  (mk_mem_secs_iff_tendsto (z := fun _ => _) (Divisors.unit_mem (X.unit n φ))).2 fun _ m =>
    mem_map.2 (univ_mem' fun _ => (X.chart n).variety.x_mem_sections (fun _ => le_rfl) (Model.sections_le_systems (isPolytope_unit φ) m))

theorem tendsto_terms_nearby (c : IsConvex D) : Tendsto (fun p : (ℕ × ℕ → X.F) × ℕ × ℕ => X.self.embed (p.1 p.2)) (((X.self.nearby D).comap mk₂).curry iteratedPairUltrafilter) (X.self.nearby D) := by
  refine nearby_of_fractions c fun U u V v ε p => ?_
  obtain ⟨t, z, l, u, v⟩ := (eventually_mem_nhdsWithin.and (((eventually_lt_nhds (half_pos p)).filter_mono nhdsWithin_le_nhds).and
    ((eventually_mem_nearby Wild.Base.convex_zero X.isConvex_first u).and (eventually_mem_nearby c X.isConvex_first v)))).exists
  have big := (X.isBig_first.smul z).1
  rw [zero_add] at u
  refine (tendsto_comap.eventually ((hasBasis_nearby D).mem_of_mem z)).mono fun a ⟨τ, x, b, y, large, near⟩ => ?_
  replace x := mem_secs_of_mem_self_secs big ⟨τ, x, rfl⟩
  replace y := mem_secs_of_mem_self_secs (Divisors.add_mem c big) ⟨b, y, rfl⟩
  obtain ⟨⟨σ, e⟩, β, f⟩ := And.intro (mk₂_surjective (X.self.fn τ)) (mk₂_surjective (X.self.fn b))
  rw [← e, ← f, ← map_mul, ← map_sub] at near
  show ∀ᶠ j : ℕ × ℕ in iteratedPairUltrafilter, _
  filter_upwards [(mk_mem_secs' big).1 (e ▸ x) u, (mk_mem_secs' (Divisors.add_mem c big)).1 (f ▸ y) v, (tendsto_mk₂ (a * σ - β)).eventually_le_const (near.trans_lt l),
    (tendsto_mk₂ σ).eventually_const_le (v := ‖mk₂ σ‖) ((sub_lt_sub_left l 1).trans_le (large.trans (congrArg norm e).ge))] with j u v near large
  obtain ⟨r, k⟩ := Line.exists_near_inverse (σ j)
  refine ⟨_, u, _, v, X.self.embed r, ?_, .inl ?_⟩ <;> simp only [← map_one X.self.embed, ← map_mul, ← map_sub, OpHom.rank_map]
  · linarith
  rw [show a j - β j * r = (a * σ - β) j * r - a j * (σ j * r - 1) by simp [sub_mul, mul_sub, mul_assoc]]
  exact (norm_sub_le_of_le (rank_mul_le_left ..) (rank_mul_le_right ..)).trans (by linarith)

theorem exists_terms_sum (c : IsConvex D) {s} {x : ι → X.F} {t : ι → X.self.flat.Fn} (m : ∀ k, t k ∈ X.self.wideSec D)
    (e : ∑ k, t k * termwise X (X.self.embed (x k)) = termwise X s) : ∃ a : ι → X.self.Fn, (∀ k, a k ∈ Diagonal.secs X D) ∧ ∑ k, a k * X.self.embed (x k) = s := by
  obtain ⟨s, rfl⟩ := mk₂_surjective s
  choose a eq lim using fun k => show X.self.IsWide D (t k) from (m k).elim (· ▸ .zero) fun ⟨_, _, l, h⟩ => h.mono l
  choose z rep using mk₂_surjective (R := X.F)
  have term (z : ℕ × ℕ → X.F) : termwise X (mk₂ z) = mk₃ fun q => X.self.embed (z (outer q)) := by simp [termwise, mk₂, mk₃]; rfl
  replace e : mk₃ ((∑ k, a k * fun _ => X.self.embed (x k)) - fun q => X.self.embed (s (outer q))) = 0 := by
    rw [map_sub, ← term, ← e, map_sum, sub_eq_zero]; exact Finset.sum_congr rfl fun k _ => by rw [map_mul, eq]; exact congrArg _ (term fun _ => x k).symm
  have late (ε : ℝ) (p : 0 < ε) : ∀ᶠ j in iteratedPairUltrafilter, ∃ b : ι → X.F, (∀ k, X.self.IsNearly ε D (X.self.embed (b k))) ∧ ‖∑ k, b k * x k - s j‖ ≤ ε := by
    have near (k) := (tendsto_comap_iff.2 ((lim k).congr fun q => (rep _).symm) : Tendsto (z <| a k ·) tripleUltrafilter ((X.self.nearby D).comap mk₂)).eventually
      (eventually_curry_iff.1 ((tendsto_terms_nearby c).eventually ((hasBasis_nearby D).mem_of_mem p)))
    refine (eventually_outer (p := fun q => ∃ b : ι → X.F, (∀ k, X.self.IsNearly ε D (X.self.embed (b k))) ∧ ‖∑ k, b k * x k - s (outer q)‖ ≤ ε) |>.1 ?_).mono
      fun _ h => h.exists.choose_spec
    filter_upwards [eventually_all.2 near, (tendsto_mk₃ _).eventually_lt_const (norm_eq_zero.2 e |>.trans_lt p)] with q near small
    obtain ⟨j, near, small⟩ := ((eventually_all.2 near).and ((tendsto_mk₂ ((∑ k, z (a k q) * fun _ => x k) - fun _ => s (outer q))).eventually_le_const (u := ε)
      (by simpa [rep] using! small))).exists
    exact ⟨_, near, by simpa using small⟩
  obtain ⟨b, top⟩ := @Free.exists_tendsto (ℕ × ℕ) ℕ (fun j => {p : ℕ × (ι → X.F) // 0 < p.1 →
    (∀ k, X.self.IsNearly (1 / (p.1 + 1)) D (X.self.embed (p.2 k))) ∧ ‖∑ k, p.2 k * x k - s j‖ ≤ 1 / (p.1 + 1)}) (fun _ => ⟨0, by simp⟩) iteratedPairUltrafilter _ atTop _ (fun _ a => a.1.1)
    fun _ m => let ⟨n, m⟩ := Filter.nonempty_of_mem m; (late _ (Nat.one_div_pos_of_nat (n := n))).mono fun _ ⟨b, h⟩ => ⟨⟨(n, b), fun _ => h⟩, m⟩
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp top
  have good := (top.eventually_gt_atTop 0).mono fun j => (b j).2
  refine ⟨fun k => mk₂ (b · |>.1.2 k), fun k => (mk_mem_secs' c).2 ((hasBasis_nearby D).tendsto_right_iff.2 fun ε p =>
    (good.and (zero.eventually_le_const p)).mono fun _ h => (h.1.1 k).mono h.2 le_rfl), ?_⟩
  have := tendsto_nhds_unique (tendsto_mk₂ ((∑ k, (b · |>.1.2 k) * fun _ => x k) - s)) (squeeze_zero' (by simp) (good.mono fun _ h => by simpa using h.2) zero)
  simpa only [norm_eq_zero, map_sub, map_sum, map_mul, sub_eq_zero] using! this

theorem exists_parts {G : Type} [AddCommGroup G] {S : ι → AddSubgroup G} {x} (m : x ∈ ⨆ i, S i) : ∃ t : ∀ i, S i, ∑ i, (t i).1 = x :=
  (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) (S · |>.toIntSubmodule) x).1 (by simpa only [Finset.mem_univ, iSup_true, ← OrderIso.map_iSup] using! m)

variable [Nonempty ι] {V : ι → P → ℝ}

theorem skoda_steps (c : ∀ i, IsConvex (V i)) (m : ℕ) : letI W := Finset.univ.sup' Finset.univ_nonempty V
    IsConvex (D - (Fintype.card ι * (1 + d)) • W) → X.self.wide.sec (D + m • W) ≤ ⨆ f : Fin m → ι, X.self.wide.sec (D + ∑ k, V (f k)) := by
  have cW : IsConvex (Finset.univ.sup' Finset.univ_nonempty V) := Finset.sup'_induction _ _ (fun _ a _ => Divisors.sup_mem a) fun i _ => c i
  induction m generalizing D with
  | zero => simp
  | succ m ih =>
    intro room
    refine (congrArg X.self.wide.sec ?_).trans_le ((Wild.Base.skoda_many X.self c 1 Finset.univ_nonempty
      (Divisors.add_mem room (Divisors.smul_mem m.cast_nonneg cW))).trans (iSup_le fun i => (congrArg X.self.wide.sec ?_).trans_le
        ((ih (D := D + V i) (by rw [add_sub_right_comm]; exact Divisors.add_mem room (c i))).trans (iSup_mono' fun f => ⟨Fin.cons i f, by simp [Fin.sum_univ_succ, add_assoc]⟩))))
    all_goals rw [Finset.card_univ]; module

theorem exists_sum [AddCommGroup E] [Module ℚ E] (exp : E →+ X.E n) (φ : ι → E) {c : ℝ} (pos : 0 < c) {s} :
    letI A := Finset.univ.sup' Finset.univ_nonempty fun i p => X.val n p (exp (φ i))
    IsConvex (D - c • A) → s ∈ Diagonal.secs X (D + A) → ∃ (κ : Type) (_ : Fintype κ) (a : κ → X.self.Fn) (ψ : κ → E),
      (∀ k, a k ∈ Diagonal.secs X D ∧ ψ k ∈ convexHull ℚ (.range φ)) ∧ ∑ k, a k * X.self.embed ((X.chart n).x (exp (ψ k))) = s := by
  set A := Finset.univ.sup' Finset.univ_nonempty fun i p => X.val n p (exp (φ i))
  intro room m
  have unit (φ) : IsConvex (X.val n · φ) := Divisors.unit_mem (X.unit n φ)
  obtain ⟨N, z, large⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (Fintype.card ι * (1 + d) / c))).exists
  have z' : (0 : ℝ) < N := mod_cast z
  let V (i p) := X.val n p (exp ((N : ℚ)⁻¹ • φ i))
  have eq : Finset.univ.sup' Finset.univ_nonempty V = (N : ℝ)⁻¹ • A := by ext p; simp [V, A, map_rat_smul, Rat.smul_def, Finset.mul₀_sup' (inv_pos.2 z').le]
  have steps := skoda_steps (X := X) (D := D) (V := V) (fun _ => unit _) N
  simp only [eq, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ z'.ne'] at steps
  have more := Divisors.add_mem room (Divisors.smul_mem (sub_nonneg.2 ((div_le_comm₀ pos z').1 large)) (Finset.sup'_induction _ _ (fun _ a _ => Divisors.sup_mem a) fun i _ => unit _ : IsConvex A))
  obtain ⟨t, sum⟩ := exists_parts (steps (by convert more using 0; exact iff_of_eq (congrArg IsConvex (by push_cast; module))) m)
  let ψ (f : Fin N → ι) := ∑ k, (N : ℚ)⁻¹ • φ (f k)
  obtain ⟨a, mem, e⟩ := exists_terms_sum (D := D) (s := s) (x := fun f => (X.chart n).x (exp (ψ f))) (t := fun f => t f * termwise X (X.self.embed ((X.chart n).x (-exp (ψ f)))))
    (by simpa only [A, sub_add_cancel] using! Divisors.add_mem ‹IsConvex (D - c • A)› (Divisors.smul_mem pos.le (Finset.sup'_induction _ _ (fun _ a _ => Divisors.sup_mem a) fun i _ => unit _ : IsConvex A)))
    (fun f => Fibres.Finer.sec_congr (F := X.self.wide) (D' := D) (X.self.wide.mul (t f).2 (monomial_mem (-exp (ψ f)))) (by ext; simp [V, ψ]))
    (by simpa only [mul_assoc, ← map_mul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, map_one, mul_one] using! sum)
  exact ⟨_, inferInstance, a, ψ, fun f => ⟨mem f, (convex_convexHull ..).sum_mem (by simp) (by simp [z.ne']) fun k _ => subset_convexHull _ _ ⟨_, rfl⟩⟩, e⟩

end FormsAsCovers.Summit.Far.Cone
