import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.InitialPoint
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.Sh
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
open Sheet hiding IsCoord ev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} {σ : Spot Th S j} (P : Th.ComplexesTheorems) (e : σ.Seed)
open Matrix (vecCons)

theorem u_mem (i) {a : S.H} (h : a ∈ S.U) : σ.u i a ∈ (S.GlobalCharacterIdeal O i).map σ.δ := map_globalCharacterIdeal_le_iff.1 le_rfl a h

theorem map_IU_le_of_succ_lt {i} (h : j.succ < i) : (S.GlobalCharacterIdeal O i).map σ.δ ≤ σ.subsequentParameterIdeal := Ideal.map_mono (le_iSup₂ (f := fun i (_ : i > j.succ) => S.GlobalCharacterIdeal O i) i h)

include P

theorem seed_coord {r : ℕ} {ι : Fin r → Fin (n + 1)} (inj : Function.Injective ι) {a : Fin r → S.H}
    (ha : ∀ i, S.IsChartUnit (σ.δ.map e.φ).centre (ι i).succ (a i)) : IsCoord (Sum.elim ![(p : e.X)] fun i => e.φ (σ.u (ι i).succ (a i))) := by
  have near := e.sheet.on.near
  have ex (l : Fin (n + 1)) : ∃ b, S.IsChartUnit (σ.δ.map e.φ).centre l.succ b ∧ ∀ i, ι i = l → a i = b := by
    obtain ⟨i, rfl⟩ | no := em (∃ i, ι i = l)
    · exact ⟨_, ha i, fun _ h => congrArg a (inj h)⟩
    · exact (near.seed.exists_isT σ.large _).imp fun _ h => ⟨h.2, fun i k => (no ⟨i, k⟩).elim⟩
  choose b hb ab using ex
  have : FFinite p σ.B := .of_completeNoetherianLocal _ _
  obtain ⟨R, _, _, f, g, c, -, _, eq, su, ker⟩ := sheet_chart P σ.large σ.stalk.flat σ.stalk.etale e.sheet
  have := IsLocalHom.of_surjective g su
  have := FFinite.of_surjective (p := p) g su
  have := (sheet_dense P σ.large e.sheet).1
  have := near.pComplete
  have co := (P.upTo σ.large).exists_coord c (a := b) (by rwa [← Pt.centre_map _ g, Pt.map_map, eq])
  rw [← ker] at co
  obtain ⟨m, y, -, h⟩ := co
  let k := RingHom.quotientKerEquivOfSurjective su
  have := coord_of_etale (t := fun l => e.φ (σ.u l.succ (b l))) (y := k ∘ y)
    ((h.comp (.of_bijective (f := k.toRingHom) k.bijective)).reindex (.refl _) (Sum.rec (fun l => by
      rw [Sum.elim_inl, ← eq, RingHom.comp_apply, Spot.u, f.map_sub, f.map_one]; rfl) fun _ => rfl)) (PComplete.mem_maximalIdeal p e.X)
    fun l => near.map_globalCharacterIdeal_le_of_near l.succ (map_pt _ σ.δ e.φ ▸ Ideal.mem_map_of_mem _ (u_mem _ (hb l).1))
  simp only [fun i => ab _ i rfl]
  have := this.comp (Function.injective_id.sumMap inj)
  rwa [Sum.elim_comp_map] at this

theorem map_map_IU_le_of_isT {i : Fin (n + 2)} {K : Ideal e.X}
    (h : ∀ l : Fin (n + 1), i ≤ l.succ → ∃ a, S.IsChartUnit (σ.δ.map e.φ).centre l.succ a ∧ e.φ (σ.u l.succ a) ∈ K) : ((S.GlobalCharacterIdeal O i).map σ.δ).map e.φ ≤ K := by
  have ex (l : Fin (n + 1)) : ∃ a, S.IsChartUnit (σ.δ.map e.φ).centre l.succ a ∧ (i ≤ l.succ → e.φ (σ.u l.succ a) ∈ K) := by
    by_cases le : i ≤ l.succ
    · exact (h l le).imp fun _ k => ⟨k.1, fun _ => k.2⟩
    · exact (e.sheet.on.near.seed.exists_isT σ.large _).imp fun _ h => ⟨h.2, fun k => (le k).elim⟩
  choose a ha m using ex
  simp only [Spot.u, RingHom.map_sub, RingHom.map_one] at m
  rw [← map_pt]
  exact (P.upTo σ.large).map_IU_le_of_chr_sub_one_mem e.sheet.on.near ha i (e.sheet.on.eq_bot.le.trans bot_le) m

theorem seed_I {a} (h : S.IsChartUnit (σ.δ.map e.φ).centre j.succ a) : σ.I.map e.φ ≤ Ideal.span {e.φ (σ.u j.succ a)} ⊔ σ.subsequentParameterIdeal.map e.φ :=
  map_map_IU_le_of_isT P e fun l le => by
    obtain k | k := le.eq_or_lt
    · exact k ▸ ⟨a, h, Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)⟩
    · exact (e.sheet.on.near.seed.exists_isT σ.large _).imp fun _ h => ⟨h.2, Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (map_IU_le_of_succ_lt k (u_mem _ h.1.1)))⟩

theorem seed_ratio {a₀ : S.U₀} (h : IsUnit (e.ψ (σ.eis.dL a₀))) :
    ∃ γ : S.U₀ → e.X, γ a₀ = 1 ∧ ∀ a : S.U₀, e.φ (σ.u j.succ a) - e.φ (σ.u j.succ a₀) * γ a ∈ σ.subsequentParameterIdeal.map e.φ := by
  have ex (a : S.U₀) : ∃ γ, (a = a₀ → γ = 1) ∧ e.φ (σ.u j.succ a) - e.φ (σ.u j.succ a₀) * γ ∈ σ.subsequentParameterIdeal.map e.φ := by
    obtain rfl | ne := eq_or_ne a a₀
    · exact ⟨1, fun _ => rfl, by rw [mul_one, sub_self]; exact zero_mem _⟩
    obtain ⟨γ, b, m, k⟩ := Ideal.mem_span_singleton_sup.1 (seed_I P e ((seed_isUnit P e a₀).1 h) (Ideal.mem_map_of_mem _ (u_mem _ a.2.1)))
    exact ⟨γ, fun k => (ne k).elim, by rwa [← k, mul_comm, add_sub_cancel_left]⟩
  choose γ a b using ex
  exact ⟨γ, a _ rfl, b⟩

theorem seed_frame {a₀} (h : S.IsChartUnit (σ.δ.map e.φ).centre j.succ a₀) {r : ℕ} (ι : Fin r ≃ Set.Ioi j) {a : Fin r → S.H}
    (ha : ∀ i, S.IsChartUnit (σ.δ.map e.φ).centre (ι i).1.succ (a i)) {w} (hw : w = e.φ ∘ fun i => σ.u (ι i).1.succ (a i)) :
    ideal w = σ.subsequentParameterIdeal.map e.φ ∧ RingHom.ker e.ρ = ideal (vecCons (e.φ (σ.u j.succ a₀)) w) ∧
      IsCoord (Sum.elim ![(p : e.X)] (vecCons (e.φ (σ.u j.succ a₀)) w)) := by
  have W : ideal w = σ.subsequentParameterIdeal.map e.φ := by
    subst hw
    refine le_antisymm (FlagBlowupChart.ideal_le.2 fun i => Ideal.mem_map_of_mem _ (map_IU_le_of_succ_lt (Fin.succ_lt_succ_iff.2 (ι i).2) (u_mem _ (ha i).1))) ?_
    simp only [Spot.subsequentParameterIdeal, Ideal.map_iSup, iSup_le_iff]
    refine fun i lt => map_map_IU_le_of_isT P e fun l le => ?_
    obtain ⟨i, k⟩ := ι.surjective ⟨l, Fin.succ_lt_succ_iff.1 (lt_of_lt_of_le lt le)⟩
    obtain rfl : (ι i).1 = l := congrArg Subtype.val k
    exact ⟨_, ha i, Ideal.subset_span ⟨i, rfl⟩⟩
  refine ⟨W, ?_, ?_⟩
  · rw [e.ker, ConeAux.ideal_cons, W, Ideal.map_sup]
    exact le_antisymm (sup_le (seed_I P e h) le_sup_right)
      (sup_le_sup_right ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ (u_mem _ h.1))) _)
  · subst hw
    convert seed_coord P e (ι := Fin.cons j fun i => (ι i).1) (a := Fin.cons a₀ a)
      (Fin.cons_injective_iff.2 ⟨fun ⟨i, k⟩ => ne_of_gt (ι i).2 k, Subtype.val_injective.comp ι.injective⟩) (Fin.cases h ha) using 2
    exact funext (Fin.cases rfl fun _ => rfl)

theorem seed_smooth : IsCoord ![(p : e.D)] := by
  choose a _ ha using e.sheet.on.near.seed.exists_isT σ.large
  obtain ⟨-, ker, c⟩ := seed_frame P e (ha _) (Fintype.equivFin _).symm (fun _ => ha _) rfl
  have := c.comp Sum.swap_leftInverse.injective
  rw [Sum.elim_swap] at this
  convert FlagBlowupChart.coord_quot this e.ρ e.onto ker
  ext i; simp

theorem seed_law {a₀} (h : S.IsChartUnit (σ.δ.map e.φ).centre j.succ a₀) : ∃ d : S.U₀ → e.X, (∀ a, (p : e.D) ∣ e.ψ (σ.eis.dL a) - e.ρ (d a)) ∧
    ∀ a b : S.U₀, ∃ y ∈ Ideal.span {(p : e.X)} ⊔ Ideal.span {e.φ (σ.u j.succ a₀)},
      e.φ (σ.u j.succ a) * d b - e.φ (σ.u j.succ b) * d a - y * e.φ (σ.u j.succ a₀) ∈ σ.subsequentParameterIdeal.map e.φ := by
  refine ⟨fun a => e.φ (S.der (σ.θ.L (σ.δ.pull (head S (j + 1 + 1) _))) (S.kummerClass a)), fun a => ?_, fun a b => ?_⟩
  · simpa only [e.comm, map_natCast, RingHom.map_sub] using map_dvd e.ψ (p_dvd_dL_sub_der_kummerClass_of_hypU σ (P.hypU σ.large) a)
  have := (sheet_dense P σ.large e.sheet).1
  obtain ⟨R, _, _, _, q, _, su, ker⟩ := AdicCompletionLimits.exists_quot (J := σ.subsequentParameterIdeal.map e.φ)
    (((Ideal.map_mono le_sup_right).trans e.ker.ge).trans (le_maximalIdeal (RingHom.ker_ne_top _)))
  have z := (Ideal.map_eq_bot_iff_le_ker q).2 ker.ge
  have on : Th.IsPointOfSheet (σ.δ.map (q.comp e.φ)) := P.on_map σ.large e.sheet.on (e.sheet.on.near.map_finite (.of_surjective q su))
  have l : j.1 + 1 + 1 ≤ n + 2 := by omega
  have law := σ.katz.law _ ⟨near_head on.near l, le_bot_iff.1 (sheet_head_le P σ.large on.near on.eq_bot.le (by omega) fun i lt => by
    rw [← z, Ideal.map_map, map_pt]; exact Ideal.map_mono (map_IU_le_of_succ_lt lt))⟩ (spot_le _) a a.2.1 b b.2.1
  have I : (S.GlobalCharacterIdeal O (Fin.last _)).map ((σ.δ.map (q.comp e.φ)).pull (head S (j + 1 + 1) _)) ≤ (Ideal.span {e.φ (σ.u j.succ a₀)}).map q := by
    have := Ideal.map_mono (f := q) (seed_I P e h)
    rw [Ideal.map_sup, z, sup_bot_eq, Ideal.map_map] at this
    rw [map_IU_pull_eq_castLE _ l, map_pt]; exact this
  have u (a) : (σ.δ.map (q.comp e.φ)).pull (head S (j + 1 + 1) _) (S.u O _ a) = q (e.φ (σ.u j.succ a)) := by
    simp only [apply_u, Pt.chr_pull, head_emb l, Spot.u, RingHom.map_sub, RingHom.map_one]; rfl
  replace law := Ideal.mul_mono (sup_le_sup_left I _) I law
  rw [u, u, spot_der P on.near, spot_der P on.near, ← map_natCast q, ← Set.image_singleton (f := q), ← Ideal.map_span, ← Ideal.map_sup, ← Ideal.map_mul] at law
  obtain ⟨_, m, k⟩ := (Ideal.mem_map_iff_of_surjective q su).1 law
  obtain ⟨y, hy, rfl⟩ := Ideal.mem_mul_span_singleton.1 m
  exact ⟨y, hy, by rw [← ker, RingHom.sub_mem_ker_iff, k, q.map_sub, q.map_mul, q.map_mul]; rfl⟩

theorem seed_germ {𝔶 : Ideal σ.Λ} (site : σ.eis.Site 𝔶 e.ψ) {a₀ : S.U₀} {γ : S.U₀ → e.X}
    (h : IsUnit (e.ψ (σ.eis.dL a₀))) (lead : ∀ a : S.U₀, e.φ (σ.u j.succ a) - e.φ (σ.u j.succ a₀) * γ a ∈ σ.subsequentParameterIdeal.map e.φ)
    {r : ℕ} (ι : Fin r ≃ Set.Ioi j) (a : Fin r → S.H) (ha : ∀ i, S.IsChartUnit σ.δ.centre (ι i).1.succ (a i))
    (M : ∀ 𝔤, σ.eis.Good 𝔤 → e.𝔢 ≤ 𝔤 → (∀ f ∈ e.Adm, RegAt e.φ e.𝔪 (𝔤.comap σ.π) f) ∧ ∀ c, σ.eis.dL c ∉ 𝔤 → ∀ b, σ.π b ∈ σ.eis.J →
      InAt e.φ e.𝔪 (𝔤.comap σ.π) (Ideal.span {(p : σ.B), σ.u j.succ c} ⊔ ideal fun i => σ.u (ι i).1.succ (a i)) (e.φ b)) :
    ∃ G : σ.eis.Germ r 𝔶 e.ψ e.φ, G.π = σ.π ∧ G.ρ = e.ρ ∧ G.t = e.φ (σ.u j.succ a₀) ∧ (∀ i, G.w i = σ.u (ι i).1.succ (a i)) ∧
      (∀ a, G.u a = σ.u j.succ a) ∧ G.γ = γ ∧ G.𝔪 = e.𝔪 ∧ ideal (e.φ ∘ G.w) = σ.subsequentParameterIdeal.map e.φ ∧ ∀ f ∈ e.Adm, G.IsFun f := by
  rw [seed_isUnit P] at h
  obtain ⟨W, ker, c⟩ := seed_frame P e h ι (a := a)
    (fun i => ⟨(ha i).1, fun l lt z m => (ha i).2 l lt (σ.δ.centre_map_le e.φ z) (σ.δ.centre_map_le e.φ m)⟩) rfl
  have fr := (coord_cons c Function.injective_id).isFrame
  rw [Function.comp_id] at fr
  have m : ideal (vecCons (p : e.X) (vecCons (e.φ (σ.u j.succ a₀)) (e.φ ∘ fun i => σ.u (ι i).1.succ (a i)))) = e.𝔪 := by
    rw [ConeAux.ideal_cons, ← ker, ← Ideal.comap_map_of_surjective' _ e.onto, Ideal.map_span, Set.image_singleton, map_natCast]; rfl
  have div {x} (k : x ∈ σ.subsequentParameterIdeal.map e.φ) (z) (eq : e.φ (σ.u j.succ a₀) * z = x) : (p : e.D) ∣ e.ρ z :=
    Ideal.mem_span_singleton.1 (m.le (frame_div fr (by rwa [W, eq])))
  replace M (𝔤) (le : 𝔤 ≤ 𝔶) (g) := M 𝔤 g fun x hx =>
    let ⟨s, hs, k⟩ := site.generic x (by rw [σ.p_eq]; exact Ideal.mem_span_singleton.1 hx)
    (g.prime.mem_or_mem (g.le k)).resolve_left fun k => hs (le k)
  refine ⟨⟨σ.π, e.ρ, e.φ (σ.u j.succ a₀), fun i => σ.u (ι i).1.succ (a i), fun a => σ.u j.succ a, γ, site, σ.onto, e.onto, e.comm, ker,
    by rwa [σ.p_eq], by rwa [W], ⟨fun a b => ?_, a₀, fun d => site.prime.not_dvd_one ?_⟩, ?_⟩, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, ?_, W, ?_⟩
  · obtain ⟨d, hd, law⟩ := seed_law P e h
    obtain ⟨y, hy, law⟩ := law a b
    replace hy : (p : e.D) ∣ e.ρ y := Ideal.mem_span_singleton.1 (m.le (by
      rw [ConeAux.ideal_cons, ConeAux.ideal_cons, ← sup_assoc]; exact Ideal.mem_sup_left hy))
    have := div (add_mem (sub_mem law (Ideal.mul_mem_right (d b) _ (lead a))) (Ideal.mul_mem_right (d a) _ (lead b))) (γ a * d b - γ b * d a - y) (by ring)
    rw [σ.p_eq]
    refine (((this.add hy).add ((hd b).mul_left (e.ρ (γ a)))).sub ((hd a).mul_left (e.ρ (γ b)))).trans (dvd_of_eq ?_)
    simp only [Function.comp_apply, RingHom.map_sub, RingHom.map_mul]; ring
  · rw [σ.p_eq] at d ⊢
    simpa using (div (lead a₀) (1 - γ a₀) (by ring)).add d
  · rw [σ.p_eq, m]
    simpa only [ConeAux.ideal_cons, Ideal.span_insert, sup_assoc] using fun 𝔤 le g => (M 𝔤 le g).2
  · simpa only [Eis.Germ.𝔪, σ.p_eq] using m
  · exact fun f hf 𝔤 le g => by simpa only [Eis.Germ.𝔪, σ.p_eq, m] using (M 𝔤 le g).1 f hf

end ArtinAllFields.EisensteinContinuation₃.Sh
