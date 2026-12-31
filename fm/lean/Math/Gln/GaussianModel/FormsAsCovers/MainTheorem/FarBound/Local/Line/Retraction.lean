import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.TermwiseLimit

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Summit.Model.Over Diagonal

variable {P α F : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {D : P → ℝ} [OpField F]

theorem termwise_mk₂ (s : ℕ × ℕ → X.F) : termwise X (mk₂ s) = mk₃ fun q => X.self.embed (s (q.1, q.2.1)) :=
  (UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => UltraPower.map_mk ..))

theorem mk₃_mem_wide {Y : X.Over} (c : IsConvex D) {a} : mk₃ a ∈ Y.wideSec D ↔ Tendsto a tripleUltrafilter (Y.nearby D) :=
  (mem_wideSec c).trans ⟨fun ⟨_, e, t⟩ => nearby_congr t (mk₃_eq_iff.1 e), fun t => ⟨_, rfl, t⟩⟩

theorem mk_pair_mem_secs_iff_tendsto (c : IsConvex D) {s : ℕ × ℕ → X.F} : mk₂ s ∈ secs X D ↔ Tendsto (X.self.embed <| s ·) iteratedPairUltrafilter (X.self.nearby D) := by
  rw [mem_sections_iff_termwise, termwise_mk₂, mk₃_mem_wide c]
  simp only [tendsto_iff_eventually, eventually_threefoldUltrafilter, eventually_pair_iff_eventually_eventually, eventually_const]

theorem exists_near_inverse (a : F) : ∃ r, ‖a * r - 1‖ ≤ 1 - ‖a‖ := by
  obtain ⟨r, e, -⟩ := Mx.regular (Matrix.scalar Unit a)
  have := Summit.Model.rk_frobenius (Matrix.scalar Unit a * r - 1) 1 (Matrix.scalar Unit a)
  rw [Matrix.mul_one, Matrix.sub_mul, e, Matrix.one_mul, sub_self] at this
  exact ⟨r () (), le_sub_iff_add_le.2 (by simpa [Mx.rk_unit] using this)⟩

theorem tendsto_terms (c : IsConvex D) : Tendsto X.self.embed (((X.self.nearby D).comap mk₂).bind (Filter.map · iteratedPairUltrafilter)) (X.self.nearby D) :=
  nearby_of_fractions c fun U u V v ε p => by
    obtain ⟨t, ⟨pos, l⟩, u, v⟩ := (Eventually.and (Ioc_mem_nhdsGT (div_pos p four_pos)) ((eventually_mem_nearby (zero_mem (convex P).Convex) X.isConvex_first u).and
      (eventually_mem_nearby c X.isConvex_first v))).exists
    have k := (X.isBig_first.smul pos).convex
    refine eventually_bind.2 (Eventually.mono (preimage_mem_comap ((hasBasis_nearby D).mem_of_mem pos)) fun s ⟨τ, m, b, n, unit, near⟩ => eventually_map.2 ?_)
    obtain ⟨⟨σ, e⟩, β, f⟩ := And.intro (mk₂_surjective (X.self.fn τ)) (mk₂_surjective (X.self.fn b))
    rw [← e, ← f, ← map_mul, ← map_sub] at near
    filter_upwards [(mk_pair_mem_secs_iff_tendsto k).1 (e ▸ PartialClassEmbedding.fn_mem m) (zero_add (t • X.first) ▸ u), (mk_pair_mem_secs_iff_tendsto (Divisors.add_mem c k)).1 (f ▸ PartialClassEmbedding.fn_mem n) v,
      (e ▸ tendsto_mk₂ σ).eventually_const_le (u := 1 - 2 * t) (by linarith), (tendsto_mk₂ (s * σ - β)).eventually_le_const (u := 2 * t) (by linarith)] with q u v x y
    obtain ⟨r, i⟩ := exists_near_inverse (σ q)
    refine ⟨_, u, _, v, X.self.embed r, ?_, .inl ?_⟩
    · rw [← map_mul, ← map_one X.self.embed, ← map_sub, OpHom.rank_map]; linarith
    rw [← map_mul, ← map_sub, OpHom.rank_map, show s q - β q * r = (s * σ - β) q * r - s q * (σ q * r - 1) by simp [sub_mul, mul_sub, mul_assoc]]
    grw [norm_sub_le, rank_mul_le_left _ r, rank_mul_le_right (s q)]; linarith

theorem exists_diagonal {l : Filter α} [l.NeBot] {G : Filter ((ℕ × ℕ) × α)} [G.IsCountablyGenerated] (h : iteratedPairUltrafilter.1.curry l ≤ G) : ∃ c : _ → α, Tendsto (fun p => (p, c p)) iteratedPairUltrafilter G := by
  classical
  obtain ⟨s, b⟩ := G.exists_antitone_basis
  have := l.nonempty_of_neBot
  refine ⟨fun p => Classical.epsilon fun a => (p, a) ∈ s (Nat.findGreatest (∃ a, (p, a) ∈ s ·) p.1), b.1.tendsto_right_iff.2 fun n _ => ?_⟩
  filter_upwards [eventually_curry_iff.1 (h (b.mem n)), (eventually_pair_iff_eventually_eventually (p := (n ≤ ·.1))).2
    (((eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop).mono fun _ l => .of_forall fun _ => l)] with p k l
  exact b.2 (Nat.le_findGreatest l k.exists) (Classical.epsilon_spec (Nat.findGreatest_spec (P := (∃ a, (p, a) ∈ s ·)) l k.exists))

variable (X) in
structure IsRetraction (l : Filter (X.self.flat.Fn → X.self.Fn)) : Prop where
  add (a b) : ∀ᶠ r in l, r (a + b) = r a + r b
  mul (a b) : ∀ᶠ r in l, r (a * b) = r a * r b
  back (s) : ∀ᶠ r in l, r (termwise X s) = s
  mem {D a} : a ∈ X.self.wideSec D → ∀ᶠ r in l, r a ∈ secs X D

variable (X) in
theorem exists_retraction : ∃ U : Ultrafilter (X.self.flat.Fn → X.self.Fn), IsRetraction X U := by
  let J := (ℕ × ℕ) × ℕ × ℕ × ℕ
  let 𝓕 : Filter J := iteratedPairUltrafilter.1.curry tripleUltrafilter
  let π : (J → X.F) →+* X.self.flat.Fn := mk₃.comp (.pi fun q => mk₂.comp (.pi fun p => Pi.evalRingHom _ ((q.1, q.2.1), q.2.2, p)))
  have swap {p : J → Prop} (h : ∀ᶠ q : ℕ × ℕ × ℕ in tripleUltrafilter, ∀ᶠ i in iteratedPairUltrafilter, p ((q.1, q.2.1), q.2.2, i)) : ∀ᶠ j in 𝓕, p j := by
    refine eventually_curry_iff.2 ?_
    simpa only [eventually_threefoldUltrafilter, eventually_pair_iff_eventually_eventually] using h
  have onto a : ∃ x, π x = a := by
    obtain ⟨a, rfl⟩ := mk₃_surjective a
    obtain ⟨x, rfl⟩ := mk₂_surjective.comp_left a
    exact ⟨fun j => x (j.1.1, j.1.2, j.2.1) j.2.2, rfl⟩
  choose ρ rep using onto
  let T := {G : Filter J // G.IsCountablyGenerated ∧ 𝓕 ≤ G}
  have : Nonempty T := ⟨⊤, inferInstance, le_top⟩
  obtain ⟨U, le⟩ := @Ultrafilter.exists_le _ (⨅ G : T, 𝓟 {c : ℕ × ℕ → ℕ × ℕ × ℕ | Tendsto (fun p => (p, c p)) iteratedPairUltrafilter.1 G.1}) <| iInf_neBot_of_directed'
    (fun ⟨G, _, a⟩ ⟨K, _, b⟩ => ⟨⟨G ⊓ K, inferInstance, le_inf a b⟩, principal_mono.2 fun _ t => (tendsto_inf.1 t).1, principal_mono.2 fun _ t => (tendsto_inf.1 t).2⟩)
    fun ⟨_, _, l⟩ => principal_neBot_iff.2 (exists_diagonal l)
  have key {β : Type} {f : J → β} {l} [IsCountablyGenerated l] (t : Tendsto f 𝓕 l) : ∀ᶠ c in U.1, Tendsto (fun p => f (p, c p)) iteratedPairUltrafilter l :=
    Eventually.mono (le (mem_iInf_of_mem ⟨_, inferInstance, t.le_comap⟩ (mem_principal_self _))) fun _ => tendsto_comap_iff.1
  have same {x y} (e : π x = π y) : ∀ᶠ c in U.1, (mk₂ fun p => x (p, c p)) = mk₂ fun p => y (p, c p) :=
    (key (f := fun j => ‖x j - y j‖) (tendsto_nhds.2 fun _ o m => swap (((mk₃_eq_iff.1 e).eventually (o.mem_nhds m)).mono fun q m =>
      tendsto_mk₂ (fun i => x ((q.1, q.2.1), q.2.2, i) - y ((q.1, q.2.1), q.2.2, i)) (o.mem_nhds (Set.mem_of_eq_of_mem (congrArg _ (mk₂.map_sub (fun i => x ((q.1, q.2.1), q.2.2, i)) fun i => y ((q.1, q.2.1), q.2.2, i))) m))))).mono fun _ => mk₂_eq_iff.2
  refine ⟨U.map fun (c : ℕ × ℕ → ℕ × ℕ × ℕ) a => mk₂ fun p => ρ a (p, c p), fun a b => ?_, fun a b => ?_, mk₂_surjective.forall.2 fun s => ?_, fun {D a} m => ?_⟩ <;>
    rw [Ultrafilter.coe_map, eventually_map]
  · exact (same (x := ρ (a + b)) (y := ρ a + ρ b) (by simp only [π.map_add, rep])).mono fun _ e => e.trans (mk₂.map_add ..)
  · exact (same (x := ρ (a * b)) (y := ρ a * ρ b) (by simp only [π.map_mul, rep])).mono fun _ e => e.trans (mk₂.map_mul ..)
  · exact same (y := (s ·.1)) ((rep _).trans (termwise_mk₂ s))
  obtain rfl | ⟨V, c, l, w⟩ := m
  · exact (same ((rep 0).trans π.map_zero.symm)).mono fun _ e => Set.mem_of_eq_of_mem (e.trans mk₂.map_zero) (secs X D).zero_mem
  have := ((hasBasis_nearby (Y := X.self) V).to_hasBasis (p' := fun _ : ℕ => True) (s' := fun n => {a | X.self.IsNearly (1 / (n + 1)) V a})
    (fun _ p => (exists_nat_one_div_lt p).imp fun _ l => ⟨trivial, fun _ => IsNearly.mono l.le le_rfl⟩) fun n _ => ⟨1 / (n + 1), by positivity, le_rfl⟩).isCountablyGenerated
  refine (key (f := (X.self.embed <| ρ a ·)) (l := X.self.nearby V) fun _ v => swap ?_).mono fun _ t => sections_mono₂ l ((mk_pair_mem_secs_iff_tendsto c).2 t)
  exact (((mk₃_mem_wide c).1 (show π (ρ a) ∈ _ from (rep a).symm ▸ (mem_wideSec c).2 w)).eventually (eventually_comap.1 (eventually_bind.1 (tendsto_terms c v)))).mono fun _ h => h _ rfl

end FormsAsCovers.Summit.Far.Line
