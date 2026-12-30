import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.LevelSetStatements

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.FanGeneratorRechoice
open Classical ArtinGalois.TFan

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma coneOf_map (τ : E → ℝ) (hτ : ∀ v, 0 < τ v) (g : List E) :
    coneOf (g.map fun v => τ v • v) = coneOf g ∧ openConeOf (g.map fun v => τ v • v) = openConeOf g := by
  have hl : (g.map fun v => τ v • v).length = g.length := List.length_map _
  let e := finCongr hl
  have he : ∀ i, (g.map fun v => τ v • v).get i = τ (g.get (e i)) • g.get (e i) := by
    intro i
    simp [e]
  have key : ∀ (p : ℝ → Prop), (∀ a b : ℝ, 0 < b → p a → p (a * b)) →
      {x | ∃ w : Fin (g.map fun v => τ v • v).length → ℝ, (∀ i, p (w i)) ∧
        x = ∑ i, w i • (g.map fun v => τ v • v).get i} =
      {x | ∃ w : Fin g.length → ℝ, (∀ i, p (w i)) ∧ x = ∑ i, w i • g.get i} := by
    intro p hp
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun j => w (e.symm j) * τ (g.get j), fun j => hp _ _ (hτ _) (hw _), ?_⟩
      refine Fintype.sum_equiv e _ _ fun i => ?_
      simp only [he, smul_smul, Equiv.symm_apply_apply]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun i => w (e i) * (τ (g.get (e i)))⁻¹, fun i => hp _ _ (inv_pos.mpr (hτ _)) (hw _), ?_⟩
      refine (Fintype.sum_equiv e _ _ fun i => ?_).symm
      rw [he, smul_smul, mul_assoc, inv_mul_cancel₀ (hτ _).ne', mul_one]
  exact ⟨key (fun a => 0 ≤ a) (fun a b hb ha => mul_nonneg ha hb.le),
    key (fun a => 0 < a) (fun a b hb ha => mul_pos ha hb)⟩

lemma linIndep_map (τ : E → ℝ) (hτ : ∀ v, 0 < τ v) (g : List E) (h : LinearIndependent ℝ g.get) :
    LinearIndependent ℝ (g.map fun v => τ v • v).get := by
  have h1 := (h.units_smul fun i => Units.mk0 (τ (g.get i)) (hτ _).ne').comp
    (finCongr (List.length_map (fun v => τ v • v) (as := g))) (Equiv.injective _)
  convert h1 using 1
  ext i
  simp [Units.smul_def]

lemma simplicialFan_map_smul (τ : E → ℝ) (hτ : ∀ v, 0 < τ v) {Ω : Set E} {F : Set (List E)} (hΩ : OpenCone Ω) (hF : IsSimplicialFan Ω F) :
    IsSimplicialFan Ω (List.map (fun v => τ v • v) '' F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro g' ⟨g, hg, rfl⟩
    obtain ⟨hne, hli, hmem⟩ := hF.gens g hg
    refine ⟨by simpa using hne, linIndep_map τ hτ g hli, ?_⟩
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact hΩ.2.2.2.2.1 u (hmem u hu) _ (hτ u)
  · rintro g' ⟨g, hg, rfl⟩ hlen k hk
    rw [List.length_map] at hlen hk
    exact ⟨g.eraseIdx k, hF.face g hg hlen k hk, by rw [List.eraseIdx_map]⟩
  · intro x hx
    obtain ⟨g, ⟨hg, hxg⟩, huniq⟩ := hF.cover x hx
    refine ⟨g.map fun v => τ v • v, ⟨⟨g, hg, rfl⟩, by rw [(coneOf_map τ hτ g).2]; exact hxg⟩, ?_⟩
    rintro g' ⟨⟨g₁, hg₁, rfl⟩, hx'⟩
    rw [(coneOf_map τ hτ g₁).2] at hx'
    rw [huniq g₁ ⟨hg₁, hx'⟩]
  · intro x hx
    obtain ⟨N, hN, hfin⟩ := hF.locfin x hx
    refine ⟨N, hN, (hfin.image (List.map fun v => τ v • v)).subset ?_⟩
    rintro g' ⟨⟨g, hg, rfl⟩, hne⟩
    rw [(coneOf_map τ hτ g).1] at hne
    exact ⟨g, ⟨hg, hne⟩, rfl⟩

lemma singleton_mem {Ω : Set E} {F : Set (List E)} (hF : IsSimplicialFan Ω F) :
    ∀ (n : ℕ) (g : List E) (v : E), g.length = n → g ∈ F → v ∈ g → [v] ∈ F := by
  intro n
  induction n with
  | zero =>
    intro g v hl hg hv
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp at hv
  | succ n ih =>
    intro g v hl hg hv
    by_cases hn : n = 0
    · subst hn
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
      rw [List.mem_singleton] at hv
      rwa [hv]
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      obtain ⟨k, hk, hki⟩ : ∃ k, k < g.length ∧ k ≠ i := by
        by_cases h0 : i = 0
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨0, by omega, Ne.symm h0⟩
      refine ih (g.eraseIdx k) _ ?_ (hF.face g hg (by omega) k hk) ?_
      · rw [List.length_eraseIdx_of_lt hk]
        omega
      · exact List.mem_eraseIdx_iff_getElem.mpr ⟨i, hi, Ne.symm hki, rfl⟩

lemma ray_unique {Ω : Set E} {F : Set (List E)} (hF : IsSimplicialFan Ω F) {g g' : List E} {v w : E}
    (hg : g ∈ F) (hv : v ∈ g) (hg' : g' ∈ F) (hw : w ∈ g') {t : ℝ} (ht : 0 < t) (he : w = t • v) : w = v := by
  have h1 := singleton_mem hF _ g v rfl hg hv
  have h2 := singleton_mem hF _ g' w rfl hg' hw
  obtain ⟨u, -, hu⟩ := hF.cover v ((hF.gens g hg).2.2 v hv)
  have e1 := hu [v] ⟨h1, fun _ => 1, fun _ => one_pos, by simp⟩
  have e2 := hu [w] ⟨h2, fun _ => t⁻¹, fun _ => inv_pos.mpr ht, by simp [he, smul_smul, inv_mul_cancel₀ ht.ne']⟩
  simpa using e2.trans e1.symm

variable {G : Type} [Group G]

lemma act_mul (act : G →* (E ≃L[ℝ] E)) (a b : G) (x : E) : act (a * b) x = act a (act b x) := by
  rw [map_mul]
  rfl

lemma act_inv (act : G →* (E ≃L[ℝ] E)) (a : G) (x : E) : act a⁻¹ (act a x) = x := by
  rw [← act_mul, inv_mul_cancel, map_one]
  rfl

lemma stab_fix (act : G →* (E ≃L[ℝ] E)) {Ω : Set E} (hP : ProperOnRays act Ω) (h0 : (0 : E) ∉ Ω) {v : E}
    (hv : v ∈ Ω) {γ : G} {t : ℝ} (ht : 0 < t) (he : act γ v = t • v) : act γ v = v := by
  have hfin := hP.2 {v} (by simpa using hv) isCompact_singleton
  have hpow : ∀ n : ℕ, act (γ ^ n) v = t ^ n • v := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, map_one, one_smul]; rfl
    | succ n ih => rw [pow_succ, act_mul, he, map_smul, ih, smul_smul, pow_succ, mul_comm]
  have := hfin.to_subtype
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨γ ^ n, v, rfl, v, rfl, t ^ n, pow_pos ht n, hpow n⟩ :
      {γ | ∃ x ∈ ({v} : Set E), ∃ y ∈ ({v} : Set E), ∃ t : ℝ, 0 < t ∧ act γ x = t • y}))
  have hg : γ ^ m = γ ^ n := congrArg Subtype.val heq
  have hne : v ≠ 0 := fun h => h0 (h ▸ hv)
  have h1 : t ^ m • v = t ^ n • v := by rw [← hpow, ← hpow, hg]
  have h2 : t ^ m = t ^ n := smul_left_injective ℝ hne h1
  have ht1 : t = 1 := by
    by_contra hne1
    exact hmn ((pow_right_inj₀ ht hne1).mp h2)
  rw [he, ht1, one_smul]

def pick (S : Set E) : E := if h : S.Nonempty then h.some else 0

omit [InnerProductSpace ℝ E] in
lemma pick_mem {S : Set E} (h : S.Nonempty) : pick S ∈ S := by
  rw [pick, dif_pos h]
  exact h.some_mem

def cls (act : G →* (E ≃L[ℝ] E)) (F : Set (List E)) (v : E) : Set E :=
  {u | (∃ g ∈ F, u ∈ g) ∧ ∃ γ, ∃ t : ℝ, 0 < t ∧ act γ v = t • u}

def rechosenRayGenerator (act : G →* (E ≃L[ℝ] E)) (F : Set (List E)) (v : E) : E :=
  if h : ∃ γ, ∃ t : ℝ, 0 < t ∧ act γ (pick (cls act F v)) = t • v then act h.choose (pick (cls act F v)) else v

lemma rechosenRayGenerator_pos (act : G →* (E ≃L[ℝ] E)) (F : Set (List E)) (v : E) :
    ∃ t : ℝ, 0 < t ∧ rechosenRayGenerator act F v = t • v := by
  unfold rechosenRayGenerator
  split_ifs with h
  · exact h.choose_spec
  · exact ⟨1, one_pos, (one_smul _ _).symm⟩

lemma rechosenRayGenerator_act (act act' : G →* (E ≃L[ℝ] E)) (c : G → ℝ) (hc : ∀ γ, 0 < c γ)
    (hact : ∀ γ (x : E), act' γ x = c γ • act γ x) {Ω : Set E} (hΩ : OpenCone Ω) (hP : ProperOnRays act Ω)
    {F : Set (List E)} (hF : IsSimplicialFan Ω F) {g : List E} (hg : g ∈ F) {v : E} (hv : v ∈ g) (γ : G) :
    act γ (rechosenRayGenerator act F v) = rechosenRayGenerator act F (act' γ v) := by
  have hne : (cls act F v).Nonempty := ⟨v, ⟨g, hg, hv⟩, 1, 1, one_pos, by rw [map_one, one_smul]; rfl⟩
  obtain ⟨⟨g₀, hg₀, hv₀⟩, δ, s, hs, hδ⟩ := pick_mem hne
  have hrep : pick (cls act F v) ∈ Ω := (hF.gens g₀ hg₀).2.2 _ hv₀
  have hex : ∀ (γ : G), act γ v = (c γ)⁻¹ • act' γ v := fun γ => by
    rw [hact, smul_smul, inv_mul_cancel₀ (hc γ).ne', one_smul]
  have hcls : cls act F (act' γ v) = cls act F v := by
    ext u
    constructor
    · rintro ⟨hu, ε, t, ht, hε⟩
      refine ⟨hu, ε * γ, (c γ)⁻¹ * t, mul_pos (inv_pos.mpr (hc γ)) ht, ?_⟩
      rw [act_mul, hex, map_smul, hε, smul_smul]
    · rintro ⟨hu, ε, t, ht, hε⟩
      refine ⟨hu, ε * γ⁻¹, c γ * t, mul_pos (hc γ) ht, ?_⟩
      rw [hact, act_mul, map_smul, act_inv, map_smul, hε, smul_smul]
  have hx : ∃ γ', ∃ t : ℝ, 0 < t ∧ act γ' (pick (cls act F v)) = t • v := by
    refine ⟨δ⁻¹, s⁻¹, inv_pos.mpr hs, ?_⟩
    have h1 := act_inv act δ v
    rw [hδ, map_smul] at h1
    conv_rhs => rw [← h1]
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  obtain ⟨t, ht, hte⟩ := hx.choose_spec
  have hx' : ∃ γ', ∃ t : ℝ, 0 < t ∧ act γ' (pick (cls act F v)) = t • act' γ v := by
    refine ⟨γ * hx.choose, t * (c γ)⁻¹, mul_pos ht (inv_pos.mpr (hc γ)), ?_⟩
    rw [act_mul, hte, map_smul, hex, smul_smul]
  unfold rechosenRayGenerator
  rw [hcls, dif_pos hx, dif_pos hx']
  obtain ⟨t', ht', hte'⟩ := hx'.choose_spec
  generalize hx'.choose = b at hte' ⊢
  generalize hx.choose = a at hte ⊢
  generalize pick (cls act F v) = r at hrep hte hte' ⊢
  have hfix : act (b⁻¹ * (γ * a)) r = r := by
    refine stab_fix act hP hΩ.2.2.2.1 hrep (t := t * (c γ)⁻¹ * t'⁻¹)
      (mul_pos (mul_pos ht (inv_pos.mpr (hc γ))) (inv_pos.mpr ht')) ?_
    have h2 : act b⁻¹ (act' γ v) = t'⁻¹ • r := by
      have h1 := act_inv act b r
      rw [hte', map_smul] at h1
      conv_rhs => rw [← h1]
      rw [smul_smul, inv_mul_cancel₀ ht'.ne', one_smul]
    rw [act_mul, act_mul, hte, map_smul, hex, map_smul, map_smul, h2, smul_smul, smul_smul]
  have h3 := congrArg (act b) hfix
  rwa [← act_mul, mul_inv_cancel_left, act_mul] at h3

lemma spanDegreePiece_main {Ω : Set E} (act act' : G →* (E ≃L[ℝ] E)) (c : G → ℝ) (hc : ∀ γ, 0 < c γ)
    (hact : ∀ γ (x : E), act' γ x = c γ • act γ x) (hΩ : OpenCone Ω) (hP : ProperOnRays act Ω)
    (F : Set (List E)) (hF : IsSimplicialFan Ω F) (hI : Inv act' F) :
    ∃ F' : Set (List E), IsSimplicialFan Ω F' ∧ Inv act F' ∧ ∀ g' ∈ F', ∃ g ∈ F, coneOf g' = coneOf g := by
  choose τ hτ hW using rechosenRayGenerator_pos act F
  have hWf : rechosenRayGenerator act F = fun v => τ v • v := funext hW
  refine ⟨List.map (rechosenRayGenerator act F) '' F, hWf ▸ simplicialFan_map_smul τ hτ hΩ hF, ⟨?_, ?_⟩, ?_⟩
  · rintro γ _ ⟨g, hg, rfl⟩
    obtain ⟨g', hg', hperm⟩ := hI.1 γ g hg
    refine ⟨_, ⟨g', hg', rfl⟩, ?_⟩
    have h1 := hperm.map (rechosenRayGenerator act F)
    rw [List.map_map] at h1 ⊢
    rwa [List.map_congr_left (f := ⇑(act γ) ∘ rechosenRayGenerator act F) (g := rechosenRayGenerator act F ∘ ⇑(act' γ)) fun v hv =>
      rechosenRayGenerator_act act act' c hc hact hΩ hP hF hg hv γ]
  · rintro γ _ ⟨g, hg, rfl⟩ hperm u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    obtain ⟨g₁, hg₁, hp₁⟩ := hI.1 γ g hg
    let Gn : Set E := {v | ∃ g ∈ F, v ∈ g}
    have hinj : Set.InjOn (rechosenRayGenerator act F) Gn := by
      rintro x ⟨gx, hgx, hx⟩ y ⟨gy, hgy, hy⟩ hxy
      rw [hW, hW] at hxy
      refine (ray_unique hF hgx hx hgy hy (t := (τ y)⁻¹ * τ x) (mul_pos (inv_pos.mpr (hτ y)) (hτ x)) ?_).symm
      rw [← smul_smul, hxy, smul_smul, inv_mul_cancel₀ (hτ y).ne', one_smul]
    have hback : ∀ L : List E, (∀ x ∈ L, x ∈ Gn) →
        (L.map (rechosenRayGenerator act F)).map (Function.invFunOn (rechosenRayGenerator act F) Gn) = L := by
      intro L hL
      rw [List.map_map]
      exact (List.map_congr_left (g := id) fun x hx => hinj.leftInvOn_invFunOn (hL x hx)).trans (List.map_id L)
    have hmap : (g.map (rechosenRayGenerator act F)).map (act γ) = (g.map (act' γ)).map (rechosenRayGenerator act F) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun x hx => rechosenRayGenerator_act act act' c hc hact hΩ hP hF hg hx γ
    rw [hmap] at hperm
    have h2 := hperm.map (Function.invFunOn (rechosenRayGenerator act F) Gn)
    rw [hback _ fun x hx => ⟨g₁, hg₁, hp₁.mem_iff.mpr hx⟩, hback g fun x hx => ⟨g, hg, hx⟩] at h2
    have h3 := hI.2 γ g hg h2 v hv
    rw [hact] at h3
    have h4 : act γ v = (c γ)⁻¹ • v := by
      conv_rhs => rw [← h3]
      rw [smul_smul, inv_mul_cancel₀ (hc γ).ne', one_smul]
    have h5 := stab_fix act hP hΩ.2.2.2.1 ((hF.gens g hg).2.2 v hv) (inv_pos.mpr (hc γ)) h4
    rw [hW, map_smul, h5]
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, hg, by rw [hWf]; exact (coneOf_map τ hτ g).1⟩

end ArtinGaloisProofs.FanGeneratorRechoice

theorem ArtinGalois.TFanR.spanDegreePiece_holds : ArtinGalois.TFanR.FanRegularAfterRescaling := by
  unfold ArtinGalois.TFanR.FanRegularAfterRescaling
  intro E _ _ _ Ω G _ act act' c hc hact hΩ hP F hF hI
  exact ArtinGaloisProofs.FanGeneratorRechoice.spanDegreePiece_main act act' c hc hact hΩ hP F hF hI
