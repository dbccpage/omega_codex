import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints.Basic
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints.Transverse
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {z : Sd F O n}

theorem IsChainPt.exists_sd (h : IsChainPt 𝔰) :
    ∃ z : Sd F O n, z.IsAt S ∧ z.pt S = 𝔰 ∧ Function.Surjective (Pt.ofChr z.ι (S.sum z.χ)) := by
  have := h.seed.prime
  have s := Ideal.Quotient.mk_surjective (I := 𝔰)
  have := CA.isCNL_of_surjective_of_nontrivial _ s
  have := IsLocalHom.of_surjective _ s
  obtain ⟨_, ι, χ, one, a, b, c⟩ := Sds.exists_chars (Ideal.Quotient.mk 𝔰) h Ideal.mk_ker (map_nonunit _)
  exact ⟨_, a, b, show Function.Surjective (Pt.ofChr ι (S.sum χ)) from c ▸ s⟩

theorem IsChainPt.of_le (h : IsChainPt 𝔰) {𝔱} (ht : S.IsSeedPt 𝔱) (le : 𝔱 ≤ 𝔰) : IsChainPt 𝔱 := by
  refine ⟨h.f1, h.deep, h.large, ht, fun i j e => ?_⟩
  obtain ⟨a, lt, l, -⟩ := ht.seed j (by omega)
  obtain ⟨b, -, -, u⟩ := h.seed.seed j (by omega)
  rw [u i (by omega) (h.chain i j e), ← u a lt (le l.zeta_mem)]
  exact l.zeta_mem

def Sd.regular (z : Sd F O n) : Set (Place p) := {w | ∃ g : F.G, ↑g ∈ w.D ∧ Function.Injective fun i => z.χ i g}

theorem Sd.IsAt.subset (h : z.IsAt S) : S.set ⊆ z.regular := fun w hw =>
  Sds.exists_injective z (w.D.subgroupOf F.G) fun _ _ e => by_contra fun ne => (BaseChange₃.ratios_free h.large.toFull h.seed ne).2 w hw <| by
    rwa [Sds.ratios_pt h.large.toFull h.has, Sds.collides_sp_iff h.has]

theorem Sd.IsAt.fresh (h : z.IsAt S) : z.regular ∈ BaseChange₃.fresh F := by
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun ne : i ≠ j =>
    (BaseChange₃.ratios_free h.large.toFull h.seed ne).1.fresh] with w hw
  exact Sds.exists_injective z (w.D.subgroupOf F.G) fun i j e => by_contra fun ne => hw i j ne <| by
    rwa [Sds.ratios_pt h.large.toFull h.has, Sds.collides_sp_iff h.has]

omit [IsCoef p O] in
theorem Sds.spares (h : ∀ i, S.Has (z.χ i)) (hr : ∀ w ∈ T, w ∉ S → w ∈ z.regular) {i j} (ne : i ≠ j) : BaseChange₃.Spares S T (sp z S i j) :=
  fun w a b c => let ⟨g, hg, inj⟩ := hr w a b; ne (inj ((collides_sp_iff h).1 c g hg))

theorem Sds.seed_up (h : z.IsAt S) (le : S ≤ T) (hr : ∀ w ∈ T, w ∉ S → w ∈ z.regular) : T.IsSeed (sp z T) := by
  simpa only [comap_down_sp h.has] using BaseChange₃.isSeed_up (Sds.seed h) le fun _ _ lt => spares h.has hr lt.ne

theorem Sd.IsAt.mono (h : z.IsAt S) (le : S.DeepLE T) (hT : T.Large) (hr : ∀ w ∈ T, w ∉ S → w ∈ z.regular) : z.IsAt T :=
  Sds.isAt h.f1 (h.deep.of_deepLE le) hT (fun i => (h.has i).mono le.le) (Sds.seed_up h le.le hr) fun i j e => by
    rw [← Sds.comap_down_sp h.has le.le, BaseChange₃.zeta_mem_down _ (Sds.spares h.has hr (by omega))]
    exact Sds.chain h i j e

theorem Sds.isAt_above (h : z.IsAt S) {ψ} (st : F.IsStep F' ψ) (m : ψ ∈ S.homs (ZMod p)) (hS : (S.above st.le).Large)
    (s : (S.above st.le).IsSeed fun i j => (sp z S i j).comap (BaseChange₃.norm S st.le)) : (z.res st.le).IsAt (S.above st.le) := by
  refine isAt st.f1.2 (fun w hw => (h.deep w hw).imp_right (·.mono st.le)) hS (has_res h.has st.le le_rfl)
    (by simpa only [comap_norm_sp h.has] using s) fun i j e => ?_
  obtain ⟨u, d⟩ := BaseChange₃.kida (S := S) st.le st.galois fun w hw g hg => (st.ker ⟨g, hg.2⟩).2 ((S.mem_homs_zmod.1 m).2.2 w hw _ hg.1)
  rw [← comap_norm_sp h.has, Ideal.mem_comap]
  exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (Sds.chain h i j e) _
    ((Fact.out : p.Prime).pos.trans_eq st.relIndex.symm)))).1 (Ideal.mem_of_dvd _ d (p_mem_ratioPrime i j))

theorem Sd.IsAt.exists_goodStep (h : z.IsAt S) {η : F.Prime → 𝔾 p → ZMod p} (hη : ∀ v ∈ S.primes, IsLocClass F v.place (η v))
    (B : F.Lev) {V : F.Lev} (le : S.DeepLE V) (hV : V.set ⊆ z.regular) {𝒬} (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) :
    ∃ ψ : F.G → ZMod p, (∀ w ∈ B, w ∉ S → BaseChange₃.Van ψ w) ∧ ∀ c ∈ V.homs (ZMod p), (∀ w ∈ S, BaseChange₃.Van c w) →
      ∃ (F' : Fld E) (T : F.Lev) (T' : F'.Lev), V ≤ T ∧ (∀ w ∈ T, w ∉ V → w ∈ 𝒬) ∧ z.GoodStep S η T T' (ψ + c) := by
  have fr : ∀ᶠ w in BaseChange₃.fresh F, w ∈ 𝒬 ∧ w ∈ z.regular ∧ w.IsDeep F.G := by
    filter_upwards [h𝒬, h.fresh, BaseChange₃.fresh_deep] with w a b c using ⟨a, b, c.1⟩
  let Ok (T : F.Lev) := S.DeepLE T ∧ T.set ⊆ z.regular ∧ V ≤ T ∧ ∀ w ∈ T, w ∉ V → w ∈ 𝒬
  have up {T T' : F.Lev} (o : Ok T) (l : T ≤ T') (new : ∀ w ∈ T', w ∉ T → w ∈ 𝒬 ∧ w ∈ z.regular ∧ w.IsDeep F.G) : Ok T' :=
    ⟨o.1.trans ⟨l, fun w a b => (new w a b).2.2⟩, fun w a => (em (w ∈ T)).elim (o.2.1 ·) fun b => (new w a b).2.1, o.2.2.1.trans l,
      fun w a c => (em (w ∈ T)).elim (o.2.2.2 w · c) fun b => (new w a b).1⟩
  have full {T} (o : Ok T) : T.Full := BaseChange₃.full_mono h.large.toFull o.1
  have has {T} (o : Ok T) (i) : T.Has (z.χ i) := (h.has i).mono o.1.le
  have seed {T} (o : Ok T) : T.IsSeed (Sds.sp z T) := Sds.seed_up h o.1.le fun _ a _ => o.2.1 a
  obtain ⟨V₁, o₁, ψ, mψ, kind, van, u, u₁, uV, τ, hτ, ram⟩ : ∃ V₁, Ok V₁ ∧ ∃ ψ ∈ V₁.homs (ZMod p), (∀ v ∈ S.primes, ∀ g ∈ Dec v, ψ g = η v g) ∧
      (∀ w ∈ B, w ∉ S → BaseChange₃.Van ψ w) ∧ ∃ u ∈ V₁, u ∉ V ∧ ∃ τ : F.G, ↑τ ∈ u.I ∧ ψ τ ≠ 0 := by
    obtain ⟨u, gen, new, F', ψ, st, m, ram, loc, -⟩ := exists_aux (B ⊔ V) (fun v => if v ∈ S.primes then η v else 0) (fun v _ => by
      split_ifs with a
      exacts [hη v a, ⟨by simp, by simp, fun b => (a (S.mem_primes.2 (S.isLevel.pPlaces_subset b))).elim⟩]) (isFrobeniusDense_of_mem_fresh fr)
    have van (w) (a : w ∈ B) (b : w ∉ S) : BaseChange₃.Van ψ w := Sds.van_of_place m fun g hg => by
      simpa [b] using loc (F.prime w) ((prime_mem_primes _).2 (Or.inl a)) g hg
    obtain ⟨τ, a, b⟩ := SetLike.not_le_iff_exists.1 ram
    obtain ⟨m₁, m₂, m₃⟩ := (mem_homs_zmod _).1 m
    refine ⟨V.add u.place, up ⟨le, hV, le_rfl, fun _ a b => (b a).elim⟩ (V.le_add _) fun w a b => gen (Or.resolve_left a b), ψ,
      (mem_homs_zmod _).2 ⟨m₁, m₂, fun w o g hg => ?_⟩, fun v hv g hg => ?_, van, _, V.mem_add_self _,
      fun a => new.notMem ((mem_primes _).2 (Or.inr a)), ⟨τ, a.2⟩, a.1, fun e => b ((st.ker _).2 e)⟩
    · by_cases c : w ∈ B
      · exact van w c (fun a => o (Or.inl (le.le a))) g (w.I_le_D hg)
      · exact m₃ w (fun a => o (Or.imp_left (Or.resolve_left · c) a)) g hg
    simpa [hv] using loc v ((mem_primes _).2 (Or.inr (le.le (S.mem_primes.1 hv)))) g hg
  have step {T} (o : Ok T) {ψ'} (m : ψ' ∈ T.homs (ZMod p)) (a : ψ' τ ≠ 0) (k : ∀ v ∈ S.primes, ∀ g ∈ Dec v, ψ' g = η v g) : ∃ F', F.IsStep F' ψ' :=
    exists_step (h.deep.of_deepLE o.1) m (fun e => a (congrFun e τ)) fun v w =>
      have hv := S.mem_primes.2 (S.isLevel.pPlaces_subset w); ⟨η v, hη v hv, k v hv⟩
  obtain ⟨V₂, l₂, new, ξ, mξ, vξ, tr⟩ := Sds.exists_van_and_forall_dzeta_add_notMem (full o₁)
    (fun s : {s : Fin (n + 1) × Fin (n + 1) // V₁.IsLink (Sds.sp z V₁ s.1 s.2)} => Sds.sp z V₁ s.1.1 s.1.2) (·.2) B _ fr
  have o₂ := up o₁ l₂ new
  refine ⟨ψ + ξ, fun w a b g hg => by simp [van w a b g hg, vξ w (Or.inr a) g hg], fun c mc vc => ?_⟩
  rw [add_right_comm]
  have m₁ := add_mem mψ (V.homs_mono o₁.2.2.1 mc)
  have r₁ : (ψ + c) τ ≠ 0 := by simpa [(V.mem_homs_zmod.1 mc).2.2 u uV τ hτ]
  have k₁ : ∀ v ∈ S.primes, ∀ g ∈ Dec v, (ψ + c) g = η v g := fun v hv g hg => by simp [kind v hv g hg, vc _ (S.mem_primes.1 hv) g hg]
  generalize ψ + c = ψ' at m₁ r₁ k₁ ⊢
  have m₂ := add_mem (V₁.homs_mono l₂ m₁) mξ
  have r₂ : (ψ' + ξ) τ ≠ 0 := by simpa [vξ u (Or.inl u₁) τ (u.I_le_D hτ)]
  have k₂ : ∀ v ∈ S.primes, ∀ g ∈ Dec v, (ψ' + ξ) g = η v g := fun v hv g hg => by
    simp [k₁ v hv g hg, vξ _ (Or.inl (o₁.1.le (S.mem_primes.1 hv))) g hg]
  obtain ⟨_, s₁⟩ := step o₁ m₁ r₁ k₁
  obtain ⟨F', st⟩ := step o₂ m₂ r₂ k₂
  obtain ⟨T, l, new, hT, hT', -, t, s⟩ := BaseChange₃.exists_level_isSeed_above (full o₂) st m₂ Sds.p_mem_ratioPrime (seed o₂) (fun i j lt => by
    rw [← Sds.comap_down_sp (has o₁) l₂, BaseChange₃.zeta_mem_down _ (Sds.spares (has o₁) (fun _ a _ => o₂.2.1 a) lt.ne)]
    obtain ⟨a, -, k, e⟩ := seed o₁ j (by omega)
    intro z
    obtain rfl := e i lt z
    exact tr ⟨(i, j), k⟩ _ m₁ (BaseChange₃.step_lift (full o₁) s₁ m₁).1) _ fr
  have o := up o₂ l new
  have m := V₂.homs_mono l m₂
  have b := h.mono o.1 hT fun _ a _ => o.2.1 a
  simp only [Sds.comap_down_sp (has o₂)] at t s
  exact ⟨F', T, T.above st.le, o.2.2.1, o.2.2.2, o.1.le, ⟨st, rfl, m, b.deep, hT, hT'⟩, k₂,
    fun a => r₂ ((S.mem_homs_zmod.1 a).2.2 u (fun a => uV (le.le a)) τ hτ), b, by rwa [Sds.ratios_pt (full o) (has o)], Sds.isAt_above b st m hT' s⟩

end ArtinAllFields.EisensteinLadder
