import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerExistence.DeeperLevelExistence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TowerMarkedPrimes
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.Fld.Lev ArtinAllFields.BaseChange₃

variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T T₂ : F.Lev}

abbrev base (F : Fld E) : Fin 2 → F.G → ℤ_[p] := Matrix.vecCons 1 ![F.dε]

abbrev Res (T : F.Lev) (𝔮 : Ideal T.Λ) : Type := FractionRing (T.Λ ⧸ 𝔮)
abbrev point (T : F.Lev) (𝔮 : Ideal T.Λ) : T.Λ →+* Res T 𝔮 := (algebraMap _ (Res T 𝔮)).comp (Ideal.Quotient.mk 𝔮)

theorem ker_point (T : F.Lev) (𝔮 : Ideal T.Λ) : RingHom.ker (point T 𝔮) = 𝔮 := by
  rw [point, ← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective _ _), ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

theorem point_eq_zero {𝔮 : Ideal T.Λ} {a : T.Λ} : point T 𝔮 a = 0 ↔ a ∈ 𝔮 := by
  rw [← RingHom.mem_ker, ker_point]

theorem charP_res {𝔮 : Ideal T.Λ} [𝔮.IsPrime] (h : (p : T.Λ) ∈ 𝔮) : CharP (Res T 𝔮) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
  rw [← map_natCast (point T 𝔮)]
  exact point_eq_zero.2 h

theorem exists_form₂ (hT : T.Full) {𝔮 : Ideal T.Λ} [𝔮.IsPrime] (h : T.IsLink 𝔮) : ∃ ω, IsForm T (point T 𝔮) (base F) ω := by
  refine exists_form (hypU_of_full hT) _ ((ker_point T 𝔮).symm ▸ isSimple_of_isLink h) (isJet_classes (fun i => .inr (by simp)) ?_) fun i => ?_
  · refine linearIndependent_unique_iff.2 ?_
    simpa [bar, Fld.σ, funext_iff] using Function.ne_iff.1 F.σ_ne_zero
  · refine point_eq_zero.2 ?_
    fin_cases i
    · simpa [zetaMul_one] using h.zeta_mem
    · simpa using h.zeta'_mem

theorem isFn_hom {η : F.G → ℤ_[p]} (h : η ∈ T.homs ℤ_[p]) : T.IsFn η := Lev.isFn_of_mem h

theorem zetaMul_add' {η η' : F.G → ℤ_[p]} (h : η ∈ T.homs ℤ_[p]) (h' : η' ∈ T.homs ℤ_[p]) :
    T.zetaMul (η + η') = T.zetaMul η + T.zetaMul η' ∧ T.zetaMul (F.dε * (η + η')) = T.zetaMul (F.dε * η) + T.zetaMul (F.dε * η') := by
  have fd : T.IsFn F.dε := Lev.isFn_dε
  constructor
  · simpa using zetaMul_add_smul (isFn_hom h) (isFn_hom h') 1
  · simpa [mul_add] using zetaMul_add_smul (fd.mul (isFn_hom h)) (fd.mul (isFn_hom h')) 1

theorem det_ne {Ω : Type} [Field Ω] (M : (Fin 2 → Ω) ≃ₗ[Ω] Fin 2 → Ω) {u v : Fin 2 → Ω} (h : u 0 * v 1 - v 0 * u 1 ≠ 0) :
    M u 0 * M v 1 - M v 0 * M u 1 ≠ 0 := by
  intro e
  have key : ∀ i, (M u i) • v - (M v i) • u = 0 := fun i => by
    apply M.injective
    rw [map_sub, map_smul, map_smul, map_zero]
    funext j
    fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination e | linear_combination (-1 : Ω) * e | ring
  have z : ∀ i, M u i = 0 := fun i => by
    have a := congrFun (key i) 0
    have b := congrFun (key i) 1
    simp at a b
    refine (mul_eq_zero.1 (show M u i * (u 0 * v 1 - v 0 * u 1) = 0 by linear_combination u 0 * b - u 1 * a)).resolve_right h
  have : u = 0 := M.map_eq_zero_iff.1 (funext z)
  exact h (by simp [this])

theorem phase3 (hT : T₂.Full) {ψ φ₀ ξ : F.G → ℤ_[p]} (hl : Lines T₂ ψ φ₀) (tw : IsTwin T₂ ψ ξ) {𝔏 : Set (Ideal T₂.Λ)} (hf : 𝔏.Finite)
    (h𝔏 : ∀ 𝔮 ∈ 𝔏, T₂.IsLink 𝔮 ∧ T₂.zetaMul ψ ∉ 𝔮) {𝒬 : Set (Place p)} (h𝒬 : 𝒬 ∈ fresh F) (hdeep : ∀ w ∈ 𝒬, w.IsDeep F.G) :
    ∃ T₃ : F.Lev, T₂.DeepLE T₃ ∧ (∀ w ∈ T₃, w ∉ T₂ → w ∈ 𝒬 ∧ ¬ Van (bar ψ) w) ∧ ∃ ξ', IsTwin T₃ ψ ξ' ∧
      ∀ 𝔮 ∈ 𝔏, ∀ (T : F.Lev) (hT : T₂ ≤ T), T₃ ≤ T → Spares T₂ T 𝔮 →
        T.zetaMul ψ * T.zetaMul (F.dε * ξ') - T.zetaMul ξ' * T.zetaMul (F.dε * ψ) ∉ 𝔮.comap (down hT) := by
  have : Finite 𝔏 := hf
  have hprime : ∀ s : 𝔏, s.1.IsPrime := fun s => (h𝔏 s.1 s.2).1.prime
  have : ∀ s : 𝔏, CharP (Res T₂ s.1) p := fun s => charP_res (h𝔏 s.1 s.2).1.p_mem
  choose ω hω using fun s : 𝔏 => exists_form₂ hT (h𝔏 s.1 s.2).1
  let a (s : 𝔏) : Fin 2 → Res T₂ s.1 := jet T₂ (point T₂ s.1) (base F) ψ
  let b (s : 𝔏) : Fin 2 → Res T₂ s.1 := jet T₂ (point T₂ s.1) (base F) ξ
  have ha : ∀ s, a s 0 ≠ 0 := fun s e => (h𝔏 s.1 s.2).2 (point_eq_zero.1 (by simpa [a, jet] using e))
  let l (s : 𝔏) : Module.Dual (Res T₂ s.1) (Fin 2 → Res T₂ s.1) := a s 0 • LinearMap.proj 1 - a s 1 • LinearMap.proj 0
  obtain ⟨h, hh, hav⟩ := exists_avoid (σ := 𝔏) hω l (fun s e => ha s (by simpa [l] using LinearMap.congr_fun e ![0, 1])) (fun s => - l s (b s))
  have hψ := tw.hom
  let 𝒰 : Set T₂.LevelClassGroup := T₂.toCl '' {g | bar ψ g ≠ 0}
  have h𝒰 : IsOpen 𝒰 := QuotientGroup.isOpenMap_coe _ (isOpen_compl_singleton.preimage (continuous_bar hψ))
  obtain ⟨g₀, hg₀, hg₀'⟩ := hl.moves
  obtain ⟨q, q', δ, pr, hq𝒰, hq𝒬, hq'𝒬⟩ := exists_fresh_pair (S := T₂) hh h𝒬 h𝒰 ⟨g₀, hg₀, g₀, hg₀', rfl⟩
  have hd := pr.fst.deep
  have hd' := pr.snd.deep
  have hnq' : q'.w ∉ T₂ := fun m => pr.snd.notMem (le_add _ _ m)
  obtain ⟨x, hx, ex⟩ := hq𝒰
  have ex' : T₂.toCl (deepPrimeFrobenius hd) = T₂.toCl x := by rw [ex]; exact (cl_coe (K := F.G) (deepPrimeFrobenius hd)).symm
  have e1 : T₂.toCl (deepPrimeFrobenius hd') = T₂.toCl (deepPrimeFrobenius hd) := by
    rw [toCl_congr (g := deepPrimeFrobenius hd * h) (x := deepPrimeFrobenius hd') (by simpa [deepPrimeFrobenius] using pr.frob), map_mul, comm_cl hh, mul_one]
  have nψ : bar ψ (deepPrimeFrobenius hd) ≠ 0 := by rw [homs_toCl (bar_mem hψ) ex']; exact hx
  have nψ' : bar ψ (deepPrimeFrobenius hd') ≠ 0 := by rw [homs_toCl (bar_mem hψ) e1]; exact nψ
  set U := (T₂.add q.w).add q'.w
  have leU : T₂ ≤ U := (le_add _ _).trans (le_add _ _)
  have hnew : ∀ w ∈ U, w ∉ T₂ → w ∈ 𝒬 ∧ ¬ Van (bar ψ) w := fun w hw hn => by
    rcases mem_add₂ hw hn with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · exact ⟨hq𝒬 ⟨g, hg, rfl⟩, fun v => nψ ((van_smul_iff (bar_add hψ) hg).1 v _ (deepPrimeFrobenius_mem_decomposition hd))⟩
    · exact ⟨hq'𝒬 ⟨g, hg, rfl⟩, fun v => nψ' ((van_smul_iff (bar_add hψ) hg).1 v _ (deepPrimeFrobenius_mem_decomposition hd'))⟩
  have hψU : ψ ∈ U.homs ℤ_[p] := homs_mono _ leU hψ
  have hξU : ξ + δ ∈ U.homs ℤ_[p] := add_mem (homs_mono _ leU tw.hom') pr.hom
  have old : ∀ w ∈ T₂, ∀ g : F.G, (g : 𝔾 p) ∈ w.D → (ξ + δ) g = ξ g := fun w hw g hg => by simp [pr.van w hw g hg]
  have vbar : ∀ w, Van ψ w → Van (bar ψ) w := fun w v g hg => by simp [bar, v g hg]
  refine ⟨U, ⟨leU, fun w hw hn => hdeep w (hnew w hw hn).1⟩, hnew, ξ + δ, ⟨hψU, hξU, fun w hw v => ?_, fun w hw => ?_, fun w hw nv a b => ?_, fun w hw => ?_, ?_⟩, ?_⟩
  · by_cases h' : w ∈ T₂
    · intro g hg; rw [old w h' g hg]; exact tw.split w h' v g hg
    · exact absurd (vbar w v) (hnew w hw h').2
  · by_cases h' : w ∈ T₂
    · exact tw.shallow w h'
    · exact .inr (.inr (hdeep w (hnew w hw h').1))
  · by_cases h' : w ∈ T₂
    · obtain ⟨g, hg, x, y⟩ := tw.onto w h' nv a b
      exact ⟨g, hg, x, (old w h' g hg).trans y⟩
    rcases mem_add₂ hw h' with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · refine OntoAt.smul hψ.1 hξU.1 hg (fun a b => onto_of_two hψU hξU hd (tau_eq_zero hψ hd pr.fst.notMem) (isUnit_of_toZMod nψ) ?_ a b) a b
      simp [tau_eq_zero tw.hom' hd pr.fst.notMem, pr.tau _ (rfl : (deepPrimeTameGenerator hd : 𝔾 p) = q.τ)]
    · refine OntoAt.smul hψ.1 hξU.1 hg (fun a b => onto_of_two hψU hξU hd' (tau_eq_zero hψ hd' hnq') (isUnit_of_toZMod nψ') ?_ a b) a b
      simp [tau_eq_zero tw.hom' hd' hnq', pr.tau' _ (rfl : (deepPrimeTameGenerator hd' : 𝔾 p) = q'.τ)]
  · obtain ⟨g, hg, x, y, z⟩ := tw.witness w hw
    exact ⟨g, hg, x, y, (old w (T₂.isLevel.pPlaces_subset hw) g hg).trans z⟩
  · obtain ⟨w, hw, x, y⟩ := tw.v₀
    exact ⟨w, leU hw, x, y⟩
  intro 𝔮 h𝔮 T hT₂ hU hs mem
  let s : 𝔏 := ⟨𝔮, h𝔮⟩
  obtain ⟨M, hM, hM'⟩ := (hω s).level T hT₂ ((ker_point T₂ 𝔮).symm ▸ hs)
  have u := hM ψ hψ
  have v := hM ξ tw.hom'
  have w := hM' h q q' δ pr (hU (le_add _ _ (mem_add_self _ _))) (hU (mem_add_self _ _))
  have add : jet T ((point T₂ 𝔮).comp (down hT₂)) (base F) (ξ + δ) = M (b s + ω s h) := by
    rw [map_add, ← v, ← w]
    obtain ⟨A, B⟩ := zetaMul_add' (T := T) (homs_mono _ hT₂ tw.hom') (homs_mono _ hU pr.hom)
    funext i
    fin_cases i
    · simp [jet, A]; rfl
    · simp [jet, B]; rfl
  have nz : a s 0 * (b s + ω s h) 1 - (b s + ω s h) 0 * a s 1 ≠ 0 := fun e => hav s (by
    simp [l] at e ⊢
    linear_combination e)
  have := det_ne M nz
  rw [← add, show M (a s) = jet T ((point T₂ 𝔮).comp (down hT₂)) (base F) ψ from u.symm] at this
  refine this ?_
  rw [Ideal.mem_comap, ← point_eq_zero, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul] at mem
  simpa [jet] using mem

end ArtinAllFieldsProofs.TowerMarkedPrimes
