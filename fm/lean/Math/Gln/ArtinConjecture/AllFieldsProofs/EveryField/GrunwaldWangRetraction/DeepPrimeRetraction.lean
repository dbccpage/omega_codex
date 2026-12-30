import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Edge
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.UniversalEdge
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.GrunwaldWangRetraction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {X S T : F.Lev}


theorem norm_one_add_p : ‖(1 + (p : ℤ_[p]) : ℤ_[p])‖ = 1 := by
  have h1 : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  rw [PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact h1.ne'), max_eq_left (by rw [norm_one]; exact h1.le), norm_one]

omit [Fact (7 ≤ p)] in
theorem one_add_p_pow_ne {n : ℕ} (hn : 0 < n) :
    (algebraMap ℚ_[p] (PadicAlgCl p) (((1 + (p : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))) ^ n ≠ 1 := by
  intro e
  have e' : (((1 + p) ^ n : ℕ) : PadicAlgCl p) = ((1 : ℕ) : PadicAlgCl p) := by
    have h3 : algebraMap ℚ_[p] (PadicAlgCl p) (((1 + (p : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) = ((1 + p : ℕ) : PadicAlgCl p) := by
      simp
    rw [Nat.cast_one, ← e, h3, Nat.cast_pow]
  have := Nat.cast_injective e'
  have h2 : 1 < 1 + p := by have := (Fact.out : p.Prime).one_lt; omega
  exact (Nat.one_lt_pow hn.ne' h2).ne' this

omit [Fact p.Prime] [Fact (7 ≤ p)] in
theorem index_ne_zero (K : LimitField p) : (K : Subgroup (𝔾 p)).index ≠ 0 := by
  have : Finite (𝔾 p ⧸ (K : Subgroup (𝔾 p))) := Subgroup.quotient_finite_of_isOpen _ K.isOpen
  exact Subgroup.index_ne_zero_of_finite

theorem exists_d_ne (𝒯 : Torus u.K) : ∃ g₀ : 𝒯.G, 𝒯.d g₀ ≠ 1 := by
  let a : ℤ_[p]ˣ := (PadicInt.isUnit_iff.2 norm_one_add_p).unit
  obtain ⟨g₁, hg₁I, hg₁⟩ := exists_mem_I_eps_eq (B.place_mem u.emb) a
  obtain ⟨N, hN0, -, hN⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (index_ne_zero F.K) g₁
  obtain ⟨e, he⟩ := CharacterCase.HalfMap.exists_equiv B F.K u.emb
  let s := e.symm ⟨g₁ ^ N, (B.place u.emb).I_le_D (pow_mem hg₁I N), hN⟩
  have hs : B.dec u.emb s.1 = g₁ ^ N := by rw [← he s]; simp [s]
  refine ⟨𝒯.π s, ?_⟩
  rw [𝒯.d_π]
  intro h1
  have hc : fixingCyclotomicCharacter s = a ^ N := by
    have := B.eps_dec (g := u.emb) (s := s.1)
    rw [hs, map_pow, hg₁] at this
    exact this.symm
  have hl := Det.coe_unitLog_eq_padicLog (fixingCyclotomicCharacter s)
  rw [h1, hc] at hl
  have hz : P.padicLogarithm (algebraMap ℚ_[p] (PadicAlgCl p) (((a ^ N : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) = 0 := by
    rw [P.padicLog_algebraMap (p := p) (PadicInt.norm_units (a ^ N)), ← hl]; simp
  have hfin := (P.padicLogarithm_eq_zero_iff (p := p) (Det.norm_unit (p := p) (a ^ N))).1 hz
  obtain ⟨m, hm, em⟩ := hfin.exists_pow_eq_one
  apply one_add_p_pow_ne (p := p) (Nat.mul_pos hN0 hm)
  rw [pow_mul, ← map_pow, ← em]
  simp [a]


omit [Fact (7 ≤ p)] in
theorem isDeep_smul {K : Subgroup (𝔾 p)} {w : Place p} (h : w.IsDeep K) {g : 𝔾 p} (hg : g ∈ K) : (g • w).IsDeep K := by
  refine ⟨fun ⟨ℓ, e⟩ => h.1 ⟨ℓ, by rwa [Place.char_smul] at e⟩, fun x hx => ?_⟩
  have h1 : g⁻¹ * x * g ∈ w.D ⊓ K := ⟨Place.mem_D_smul.1 hx.1, K.mul_mem (K.mul_mem (K.inv_mem hg) hx.2) hg⟩
  have h2 := h.2 h1
  simp only [epsKer, MonoidHom.mem_ker] at h2 ⊢
  simpa [map_mul, map_inv, mul_comm, mul_left_comm, mul_assoc] using h2

omit [Fact (7 ≤ p)] in
theorem not_mem_prime_of_char {K : Subgroup (𝔾 p)} {v w : Place p} (h : w.char ≠ v.char) : w ∉ v.prime K := by
  rintro ⟨g, -, rfl⟩; exact h (Place.char_smul g v)

theorem exists_extendsLogCyclotomic (S : F.Lev) : ∃ d, ExtendsLogCyclotomic 𝒯 S d := by
  classical
  have hp : p ≠ 2 := F.odd
  have hK : TotallyComplex (F.K : Subgroup (𝔾 p)) := E.complex.mono F.le
  obtain ⟨q, hqo, -, -, hqS, -, hqe, -⟩ := chebotarev (K := F.K) S.isLevel.toIsPrimeSet (one_mem _) (𝓜 := ∅) Set.countable_empty
  have hqp : q.w ∉ pPlaces p := fun h => hqo.moving ⟨p, h⟩
  have hqd : q.IsDeep F.K := ⟨hqo, (Place.IsFrob.isDeep_iff hqp hqo.isFrob).2 (by rw [hqe, map_one])⟩
  set T : Set (Place p) := S.set ∪ q.w.prime F.K with hTdef
  have hT : IsLevel (F.K : Subgroup (𝔾 p)) T := S.isLevel.union (Place.isPrimeSet_prime _ _)
  obtain ⟨Q, hQ, hQd, hon⟩ := Aux.exists_onto (𝒜 := Set.univ) hp hK hT
    (fun g hg => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨trivial, hg⟩))
  obtain ⟨n, ⟨eG⟩⟩ := IsFiniteZpModule.exists_basis (p := p) 𝒯.G
  obtain ⟨g₀, hg₀⟩ := exists_d_ne (B := B) (u := u) 𝒯
  obtain ⟨ee, hee⟩ := CharacterCase.HalfMap.exists_equiv B F.K u.emb
  obtain ⟨ft, hft⟩ := Aux.AuxiliaryPrimeExistence₃.exists_tau_char hqd
  let v : Bool → Place p := fun b => cond b (B.place u.emb) q.w
  let coord (i : Fin n) : Multiplicative (Fin n → ℤ_[p]) →ₜ* Multiplicative ℤ_[p] :=
    Aux.mulHom (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ_[p]) i) (continuous_apply i)
  let c : Fin n → ℤ_[p] := (eG g₀).toAdd
  let f (i : Fin n) : ∀ b : Bool, ↥((v b).D ⊓ F.K) →ₜ* Multiplicative ℤ_[p] := fun b => match b with
    | true => (coord i).comp ((eG : 𝒯.G →ₜ* _).comp (𝒯.π.comp (ee.symm : ↥((B.place u.emb).D ⊓ F.K) →ₜ* _)))
    | false => (Aux.mulHom (AddMonoidHom.mulRight (c i)) (show Continuous (AddMonoidHom.mulRight (c i)) from continuous_mul_const _)).comp ft
  have hu : B.place u.emb ∈ pPlaces p := B.place_mem u.emb
  have hv : ∀ b, v b ∈ T := by
    rintro (_ | _)
    · exact Or.inr (Place.mem_prime_self _ _)
    · exact Or.inl (S.isLevel.pPlaces_subset hu)
  have hchar : q.w.char ≠ (B.place u.emb).char := fun e => hqp (by rw [pPlaces, Set.mem_ofPred_eq, e]; exact hu)
  have hinj : ∀ b b', ∀ g ∈ (F.K : Subgroup (𝔾 p)), g • v b = v b' → b = b' := by
    rintro (_ | _) (_ | _) g - e
    · rfl
    · exact absurd (by simpa [v, Place.char_smul] using congrArg Place.char e) hchar
    · exact absurd (by simpa [v, Place.char_smul] using congrArg Place.char e) hchar.symm
    · rfl
  choose Fi h1 h2 h3 using fun i => hon.exists_char v hv hinj (f i)
  have hunr : ∀ i, ∀ w ∉ T ∪ Q, ∀ x : (F.K : Subgroup (𝔾 p)), ↑x ∈ w.I → Fi i x = 1 := by
    intro i w hw x hx
    refine h3 i w (fun h => hw (Or.inr h)) (fun b hb => hw (Or.inl ?_)) x hx
    obtain ⟨g, hg, rfl⟩ := hb
    exact hT.stable g hg _ (hv b)
  choose Gi hGi using fun i => Aux.exists_cl (S := T ∪ Q) (Fi i) (hunr i)
  obtain ⟨Φ, hΦ⟩ := Aux.exists_pi Gi
  let T₁ : F.Lev := ⟨T ∪ Q, hT.union hQ.primeSet⟩
  let φ : T₁.LevelClassGroup →ₜ* 𝒯.G := (eG.symm : Multiplicative (Fin n → ℤ_[p]) →ₜ* 𝒯.G).comp Φ
  have hφ : ∀ x : F.G, φ (T₁.toCl x) = eG.symm (Multiplicative.ofAdd fun j => (Fi j x).toAdd) := by
    intro x
    have e1 : T₁.toCl x = cl (F.K : Subgroup (𝔾 p)) (T ∪ Q) x.1 := (cl_of_mem x.2).symm
    show eG.symm (Φ (T₁.toCl x)) = _
    rw [e1, hΦ _ (fun j => (Fi j x).toAdd) (fun j => by rw [hGi j x.1 x.2]; rfl)]
  have hφ1 : ∀ x : F.G, (∀ j, Fi j x = 1) → φ (T₁.toCl x) = 1 := by
    intro x hx
    rw [hφ x]
    simp only [hx, toAdd_one]
    exact map_one _

  have hD : ∀ w ∈ T, (∀ b, w ∉ (v b).prime F.K) → ∀ x : F.G, ↑x ∈ w.D → φ (T₁.toCl x) = 1 :=
    fun w hw hb x hx => hφ1 x fun j => h2 j w hw hb x hx
  have hnotu : ∀ w, w ∉ pPlaces p → w ∉ (B.place u.emb).prime F.K := fun w hw =>
    not_mem_prime_of_char (fun e => hw (by rw [pPlaces, Set.mem_ofPred_eq, e]; exact hu))
  have hnotq : ∀ w ∈ S.set, w ∉ q.w.prime F.K := by rintro w hw ⟨g, -, rfl⟩; exact hqS g hw
  have hnotq' : ∀ w ∈ pPlaces p, w ∉ q.w.prime F.K := by
    rintro w hw ⟨g, -, rfl⟩; exact hqp (Place.smul_mem_pPlaces.1 hw)
  have here : ∀ g, φ (T₁.toCl (B.loc F.K u.emb g)) = 𝒯.π g := by
    intro g
    have hx : ((B.loc F.K u.emb g : F.G) : 𝔾 p) ∈ (v true).D := by
      show B.dec u.emb g.1 ∈ (B.place u.emb).D
      rw [← hee g]; exact (ee g).2.1
    have e2 : ∀ j, Fi j (B.loc F.K u.emb g) = coord j (eG (𝒯.π g)) := fun j => by
      rw [h1 j true (B.loc F.K u.emb g) hx]
      show coord j (eG (𝒯.π (ee.symm _))) = _
      have : ee.symm ⟨((B.loc F.K u.emb g : F.G) : 𝔾 p), hx, (B.loc F.K u.emb g).2⟩ = g :=
        ee.symm_apply_eq.2 (Subtype.ext (hee g).symm)
      rw [this]
    have e3 : (Multiplicative.ofAdd fun j => (Fi j (B.loc F.K u.emb g)).toAdd) = eG (𝒯.π g) :=
      Multiplicative.toAdd.injective (funext fun j => by show (Fi j _).toAdd = _; rw [e2 j]; rfl)
    rw [hφ, e3, ContinuousMulEquiv.symm_apply_apply]
  let r : Retr 𝒯 (Gal.wildLev F) T₁ :=
    { φ := φ
      here := here
      away := ⟨fun w hw x hx => hD w (Or.inl (S.isLevel.pPlaces_subset hw.1))
          (by rintro (_ | _); exact hnotq' w hw.1; exact hw.2) x hx,
        fun w hw => absurd hw (Set.notMem_empty w)⟩ }
  have htame : ∀ w ∈ S.set, w ∉ pPlaces p → ∀ x : F.G, ↑x ∈ w.D → φ (T₁.toCl x) = 1 :=
    fun w hw hwp x hx => hD w (Or.inl hw) (by rintro (_ | _); exact hnotq w hw; exact hnotu w hwp) x hx
  have hdeep : S.DeepLE T₁ := by
    refine ⟨fun w hw => Or.inl (Or.inl hw), fun w hw hwS => ?_⟩
    rcases hw with (h | ⟨g, hg, rfl⟩) | h
    · exact absurd h hwS
    · exact isDeep_smul hqd.deep hg
    · exact hQd w h
  have hτ : 𝒯.d (φ (T₁.toCl ⟨q.τ, hqd.isTau.1.2⟩)) ≠ 1 := by
    have hx : ((⟨q.τ, hqd.isTau.1.2⟩ : F.G) : 𝔾 p) ∈ (v false).D := q.w.I_le_D hqd.isTau.1.1
    have e2 : ∀ j, Fi j ⟨q.τ, hqd.isTau.1.2⟩ = Multiplicative.ofAdd (c j) := fun j => by
      rw [h1 j false _ hx]
      simp only [f, ContinuousMonoidHom.comp_toFun]
      erw [hft]
      show Multiplicative.ofAdd (1 * c j) = _
      rw [one_mul]
    have e3 : (Multiplicative.ofAdd fun j => (Fi j ⟨q.τ, hqd.isTau.1.2⟩).toAdd) = eG g₀ :=
      Multiplicative.toAdd.injective (funext fun j => by show (Fi j _).toAdd = _; rw [e2 j]; rfl)
    rw [hφ, e3, ContinuousMulEquiv.symm_apply_apply]
    exact hg₀
  exact ⟨fun g => 𝒯.d (φ (T₁.toCl g)), T₁, r, hdeep,
    ⟨fun w hw x hx => htame w hw.1.1 hw.1.2 x hx, fun w hw x hx => htame w hw.1 hw.2 x (Place.I_le_D _ hx)⟩,
    fun _ => rfl, q.w, by simpa using hqS 1, ⟨q.τ, hqd.isTau.1.2⟩, hqd.isTau.1.1, hτ⟩


omit [Fact (7 ≤ p)] [B.Over F.G] in
theorem deepLE_of_vis {Xs Qs : Set (Place p)} {S T : F.Lev} (h : IsVisibleExtension Xs Qs S T) : S.DeepLE T := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact ih.trans st.1

theorem extendsLogCyclotomic_dee : ExtendsLogCyclotomic 𝒯 S (logCyclotomicExtension 𝒯 S) := Classical.epsilon_spec (exists_extendsLogCyclotomic (B := B) (u := u) S)

theorem eventually_mods_nonempty_uRetr {Q : F.Lev} (fx : ∀ w ∈ X, w.IsFixed) (l : X ≤ S) (q : Q ≤ S) :
    ∀ᶠ T in mods X S Q, Nonempty (TameUnramifiedRetraction 𝒯 X S T) := by
  obtain ⟨T₁, r₁, hST₁, htame, hdd, -⟩ := extendsLogCyclotomic_dee (𝒯 := 𝒯) (S := S)
  intro S' hS'
  have hU : S'.DeepLE (S' ⊔ T₁) := ⟨le_sup_left, fun w hw hwS' => by
    rcases hw with hw | hw
    · exact absurd hw hwS'
    · exact hST₁.deep w hw (fun h => hwS' (hS'.le h))⟩
  obtain ⟨T₀, hT₀, hvis, -⟩ := exists_deepLE_vis_tameKer_ne_top (X := X) (Q := Q) (sup_le (l.trans hS'.le) (q.trans hS'.le)) hU
  refine ⟨T₀, hS'.trans (hU.trans hT₀), hvis, fun T hT => ?_⟩
  have hsub : T₁.set ⊆ T.set := fun w hw => (deepLE_of_vis hT).le (hT₀.le (Or.inr hw))
  let φ : T.LevelClassGroup →ₜ* 𝒯.G := r₁.φ.comp (Cl.map (le_refl F.G) hsub)
  have hφ : ∀ g : F.G, φ (T.toCl g) = r₁.φ (T₁.toCl g) := fun g => by
    show r₁.φ (Cl.map (le_refl F.G) hsub (T.toCl g)) = _
    rw [← cl_of_mem g.2, Cl.map_cl _ _ g.2, cl_of_mem g.2]
  refine ⟨⟨⟨φ, fun g => by rw [hφ]; exact r₁.here g, ⟨fun w hw x hx => ?_, fun w hw => absurd hw (Set.notMem_empty w)⟩⟩,
    ⟨fun w hw => absurd hw (Set.notMem_empty w), fun w hw x hx => by rw [hφ]; exact htame.unr w hw x hx⟩,
    fun g => by rw [hφ]; exact hdd g⟩⟩
  rw [hφ]
  by_cases hwp : w ∈ pPlaces p
  · exact r₁.away.triv w ⟨hwp, hw.2⟩ x hx
  · exact htame.triv w ⟨⟨l hw.1, hwp⟩, fx w hw.1⟩ x hx

end ArtinAllFieldsProofs.GrunwaldWangRetraction
