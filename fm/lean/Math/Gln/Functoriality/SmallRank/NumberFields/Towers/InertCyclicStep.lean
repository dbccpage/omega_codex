import Gln.Functoriality.SmallRank.Parts.Part02
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.DecompositionGroupRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TensorPolarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.SplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField

noncomputable section
namespace PolarisedDeformation
namespace hs

def un (m : ℕ) [NeZero m] (x : WeilDeligneTheory.Pt) : BaseChangeAndInduction.Chr x :=
  (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc m).comp (MonoidHom.mk' (fun a : x.Kˣ => Multiplicative.ofAdd (((WeilDeligneTheory.F.od (v := x.v) a : ℤ)) : ZMod m))
    fun a b => by rw [WeilDeligneTheory.F.completion_ord_mul, Int.cast_add, ofAdd_add])

lemma unramifiedChar_apply_eq_one (m : ℕ) [NeZero m] (x : WeilDeligneTheory.Pt) {a : x.Kˣ} (h : WeilDeligneTheory.F.od (v := x.v) a = 0) : un m x a = 1 := by
  simp [un, h]

lemma continuous_unramifiedChar₂ (m : ℕ) [NeZero m] (x : WeilDeligneTheory.Pt) : Continuous (un m x) := by
  refine continuous_of_continuousAt_one _ ?_
  have : ∀ᶠ a in nhds (1 : x.Kˣ), un m x a = 1 := by
    filter_upwards [(WeilDeligneTheory.F.isOpen_completionUnits x.v).mem_nhds (one_mem (WeilDeligneTheory.F.CompletionUnits x.v))] with a ha
    exact unramifiedChar_apply_eq_one m x ha
  exact (tendsto_nhds_of_eventually_eq (by simpa using this))

lemma unramifiedChar_pow_eq_one (m : ℕ) [NeZero m] (x : WeilDeligneTheory.Pt) : un m x ^ m = 1 := by
  ext a
  simp only [MonoidHom.pow_apply, MonoidHom.one_apply]
  rw [un, MonoidHom.comp_apply, ← map_pow]
  simp [← ofAdd_nsmul]

lemma unramifiedChar_ne_one {m : ℕ} [NeZero m] (hm : 1 < m) (x : WeilDeligneTheory.Pt) : un m x ≠ 1 := fun e => by
  obtain ⟨π, hπ⟩ := WeilDeligneTheory.F.ex_pi x.v
  have h1 := DFunLike.congr_fun e π
  simp only [MonoidHom.one_apply, un, MonoidHom.comp_apply] at h1
  have h2 := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc_injective m (h1.trans (map_one _).symm)
  have : Fact (1 < m) := ⟨hm⟩
  simp [MonoidHom.mk', hπ] at h2

lemma cond_un_eq_zero (m : ℕ) [NeZero m] (x : WeilDeligneTheory.Pt) : WeilDeligneTheory.cond x (un m x) = 0 :=
  Nat.le_zero.1 (Nat.sInf_le fun u hu _ => unramifiedChar_apply_eq_one m x (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 hu))

lemma step_conj_mem_gal {m : ℕ} {K M : Fld} (st : Step m K M) {g h : G} (hg : g ∈ Gal K) (hh : h ∈ Gal M) :
    g * h * g⁻¹ ∈ Gal M := by
  obtain ⟨ξ, hξ, hk, -⟩ := st.2.2.2.2.1
  have hK : Gal M ≤ Gal K := Gal_anti st.2.2.2.1
  have h1 : h ∈ Gal K := hK hh
  have m1 := mul_mem (mul_mem hg h1) (inv_mem hg)
  refine (hk _ m1).1 ?_
  have e1 : ξ h = 1 := (hk _ h1).2 hh
  have e2 : ξ (g * g⁻¹) = ξ g * ξ g⁻¹ := hξ _ hg _ (inv_mem hg)
  have e3 : ξ 1 = 1 := (hk 1 (one_mem _)).2 (one_mem _)
  rw [hξ _ (mul_mem hg h1) _ (inv_mem hg), hξ _ hg _ h1, e1, mul_one, ← e2, mul_inv_cancel, e3]

theorem fld {m : ℕ} {K : Fld} [NumberField K] {T : Finset (Ideal Zb)} (hm : m.Prime) (hK : Fd K)
    (hT : GreenbergWilesCohomology.Reps (kp K) T) (hS : ∀ P ∈ T, Spl K P) :
    ∃ M₀ : Fld, Step m K M₀ ∧ ∀ P ∈ T, Ine P ⊓ Gal K ≤ Gal M₀ ∧ ∃ g ∈ loc K P, g ∉ Gal M₀ := by
  obtain ⟨cm, uK⟩ := fd_cm K hK
  haveI := cm
  haveI : NeZero m := ⟨hm.ne_zero⟩
  have mx := hT.1
  let pv : {P // P ∈ T} → AutomorphicTensorProduct.Pl K := fun P => (pt K P.1 (mx _ P.2)).v
  let R : Finset (AutomorphicTensorProduct.Pl K) := T.attach.image pv
  obtain ⟨M, _, _, s, σ, ξ, C, ok, -, hξ⟩ := AutomorphicTensorProduct.grunwaldWangPrimeDegreeSplit_holds K m K R (fun v => un m (WeilDeligneTheory.ptV K v)) uK hm inferInstance
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ (fun v hv => ⟨continuous_unramifiedChar₂ m _, unramifiedChar_pow_eq_one m _, fun _ => by
      obtain ⟨⟨P, hP⟩, -, rfl⟩ := Finset.mem_image.1 hv
      haveI := mx P hP
      have sp : AutomorphicTensorProduct.Split (k := K) (pt K P (mx P hP)).v := (ke.spl_iff K P _).1 (hS P hP)
      refine ⟨sp, fun hc => ?_⟩
      obtain ⟨⟨Q, hQ⟩, -, e⟩ := Finset.mem_image.1 hc
      haveI := mx Q hQ
      obtain ⟨s, hs, hk⟩ := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.exists_s K
      have e1 := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conjPlace_place (k := K) P hs hk
      haveI := WeilDeligneTheory.max_smul s (mx P hP)
      have e2 : AutomorphicTensorProduct.cv (k := K) (pt K P (mx P hP)).v = CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K (s • P) := e1
      have e3 : Q.under (𝓞 K) = (s • P).under (𝓞 K) := congrArg HeightOneSpectrum.asIdeal (e.trans e2)
      obtain ⟨g, hg, e4⟩ := trans_primes K Q (s • P) e3
      have e5 : P = (s⁻¹ * g) • Q := by rw [mul_smul, ← e4, inv_smul_smul]
      have hs' : s ∈ Gal (kp K) := by rw [← kb.maximalReal_eq_maximalReal K]; exact hs
      have e6 : Q = P := hT.2 Q hQ P hP ⟨_, mul_mem (inv_mem hs') (Gal_anti inf_le_left hg), e5⟩
      subst e6
      exact sp e.symm⟩)
  have st := step_of_cyc C hm ok hK
  refine ⟨M, st, fun P hP => ?_⟩
  haveI := mx P hP
  have hv : (pt K P (mx P hP)).v ∈ R := Finset.mem_image.2 ⟨⟨P, hP⟩, Finset.mem_attach _ _, rfl⟩
  have hl := hξ _ hv
  have pl := AutomorphicTensorProduct.fl.places K M m s σ ξ C hm (pt K P (mx P hP)).v
  have nS : ¬ AutomorphicTensorProduct.SplitIn C.le (pt K P (mx P hP)).v := fun h => unramifiedChar_ne_one hm.one_lt _ (hl.symm.trans (pl.2.1.1 h))
  have uI : AutomorphicTensorProduct.UnrIn C.le (pt K P (mx P hP)).v := pl.2.2.2.1.2 (hl ▸ cond_un_eq_zero m _)
  refine ⟨BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn C.le uI rfl, ?_⟩
  by_contra hn
  push Not at hn
  refine nS ((ke.splitIn_iff K M P (mx P hP) C.le).2 fun g hg x hx => ?_)
  obtain ⟨x1, x2⟩ := Subgroup.mem_inf.1 hx
  have h1 : g⁻¹ * x * g ∈ loc K P :=
    Subgroup.mem_inf.2 ⟨mem_Dec_smul.1 x1, mul_mem (mul_mem (inv_mem hg) x2) hg⟩
  have := step_conj_mem_gal st hg (hn _ h1)
  simpa [mul_assoc] using this

end hs
end PolarisedDeformation
end
end
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField

noncomputable section
namespace PolarisedDeformation
namespace hs

lemma rel_perm {α β : Type} (R : α → β → Prop) {m : ℕ} (A : Fin m → α) (B : ℕ → β) (κ : Fin m → ℕ)
    (hk : ∀ j, κ j < m) (inj : Function.Injective κ) (h : ∀ j, R (A j) (B (κ j))) :
    Multiset.Rel R (Finset.univ.val.map A) ((Multiset.range m).map B) := by
  have e : Finset.univ.image κ = Finset.range m :=
    Finset.eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (hk j)) (by simp [Finset.card_image_of_injective _ inj])
  have e2 : (Multiset.range m).map B = Finset.univ.val.map fun j => B (κ j) := by
    have : Multiset.range m = (Finset.range m).val := rfl
    rw [this, ← e, Finset.image_val_of_injOn inj.injOn, Multiset.map_map]
    rfl
  rw [e2, Multiset.rel_map]
  exact Multiset.rel_refl_of_refl_on fun j _ => h j

variable {l : ℕ} [Fact l.Prime]

lemma st_xi {m : ℕ} {K M : Fld} (st : Step m K M) : ∃ Ξ : G → Multiplicative (ZMod m), IsHom (Gal K) Ξ ∧
    ∀ g ∈ Gal K, Ξ g = 1 ↔ g ∈ Gal M := by
  obtain ⟨ξ, hξ, hk, -⟩ := st.2.2.2.2.1
  exact ⟨ξ, hξ, hk⟩

lemma multiplicative_zmod_pow_eq_one₄ {m : ℕ} [NeZero m] (x : Multiplicative (ZMod m)) : x ^ m = 1 := by
  show Multiplicative.ofAdd (m • Multiplicative.toAdd x) = 1
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rfl

lemma tau (ι : Ql l ≃+* ℂ) {K : Fld} {P : Ideal Zb} {s : ℕ} {ϑ : G → ℂˣ} (hD : Dec P ≤ Gal K) (hs : s.Prime)
    (tm : Tm K P s ϑ) : ∃ τ : G → (Ol l)ˣ, Tame P s τ ∧ ∀ g ∈ Ine P, ι ((τ g : Ol l) : Ql l) = ϑ g := by
  have iK : ∀ {g}, g ∈ Ine P → g ∈ Ine P ⊓ Gal K := fun h => ⟨h, hD (Ine_le_Dec _ h)⟩
  obtain ⟨t1, ⟨N, fN, t2⟩, t3, g₀, hg₀, o₀⟩ := tm
  let x : G → Ql l := fun g => if g ∈ Ine P then ι.symm (ϑ g) else 1
  have xs : ∀ g, x g ^ s = 1 := fun g => by
    by_cases h : g ∈ Ine P
    · simp only [x, if_pos h, ← map_pow, ← Units.val_pow_eq_pow_val, t3 g (iK h), Units.val_one, map_one]
    · simp [x, if_neg h]
  choose τ hτ using fun g => WeilDeligneTheory.root_unit (l := l) (x := x g) hs.ne_zero (xs g)
  have inj : ∀ {a b : (Ol l)ˣ}, ((a : Ol l) : Ql l) = ((b : Ol l) : Ql l) → a = b :=
    fun e => Units.ext (Subtype.ext e)
  have hi : ∀ g ∈ Ine P, ι ((τ g : Ol l) : Ql l) = ϑ g := fun g h => by
    rw [hτ, show x g = ι.symm (ϑ g) from if_pos h, RingEquiv.apply_symm_apply]
  refine ⟨τ, ⟨fun a ha b hb => inj ?_, fun g => inj ?_, ⟨g₀, hg₀.1, fun e => ?_⟩, N, fN, fun g hg => inj ?_⟩, hi⟩
  · apply ι.injective
    have := t1 a (iK ha) b (iK hb)
    simp only [Units.val_mul, MulMemClass.coe_mul, map_mul, hi a ha, hi b hb, hi _ (mul_mem ha hb), this]
  · simp [hτ, xs]
  · have e1 := hi g₀ hg₀.1
    rw [e] at e1
    have e2 : ϑ g₀ = 1 := Units.ext (by rw [← e1]; simp)
    rw [e2, orderOf_one] at o₀
    exact hs.one_lt.ne o₀
  · apply ι.injective
    rw [hi g hg.1, t2 g (iK hg.1) hg.2]
    simp

variable {m s : ℕ} {K M : Fld} {P : Ideal Zb} {τ : G → (Ol l)ˣ} {φ : G}

lemma frob_act (hP : P.IsMaximal) [Fact s.Prime] (hs : (s : Zb) ∉ P) (hτ : Tame P s τ) (hφ : IsFrob K P φ) (hd : φ ∈ Dec P) (j : ℕ) :
    ∀ σ ∈ Ine P, τ (φ ^ j * σ * (φ ^ j)⁻¹) = τ σ ^ GaloisComparison.qq K P ^ j := by
  have := hP
  induction j with
  | zero => intro σ _; simp
  | succ j ih =>
    intro σ hσ
    have a : φ * σ * φ⁻¹ ∈ Ine P := by simpa using WeilDeligneTheory.conj_Ine (inv_mem hd) hσ
    rw [show φ ^ (j + 1) * σ * (φ ^ (j + 1))⁻¹ = φ ^ j * (φ * σ * φ⁻¹) * (φ ^ j)⁻¹ by group, ih _ a,
      WeilDeligneTheory.tame_rel hs hτ hd hφ hσ, ← pow_mul, pow_succ, mul_comm]

lemma act [NumberField K] (hP : P.IsMaximal) (st : Step m K M) (hD : Dec P ≤ Gal K) [Fact s.Prime]
    (hs : (s : Zb) ∉ P) (hτ : Tame P s τ) (hφ : IsFrob K P φ) (hu : Ine P ⊓ Gal K ≤ Gal M) {g : G}
    (hg : g ∈ Dec P) : ∃ j : ℕ, (∀ σ ∈ Ine P, τ (g * σ * g⁻¹) = τ σ ^ GaloisComparison.qq K P ^ j) ∧ (φ ^ j)⁻¹ * g ∈ Gal M := by
  have fM : FiniteDimensional ℚ M := st.2.1.1.fd
  have := hP
  obtain ⟨h1, h2, -, N, fN, h3⟩ := id hτ
  obtain ⟨N', _, le, hn⟩ := exists_normal (N ⊔ M)
  have lN : N ≤ N' := le_sup_left.trans le
  have lM : M ≤ N' := le_sup_right.trans le
  obtain ⟨j, i, hi, n, hn', rfl⟩ := CharactersWithLocalConditions.cyc N' (st.2.2.2.1.trans lM) hφ (hD hg) hg
  have hd : φ ∈ Dec P := (WeilDeligneTheory.frob_loc hφ).1
  have dj := pow_mem hd j
  have i1 : i ∈ Dec P := Ine_le_Dec _ hi.1
  have n1 : n ∈ Dec P := by
    have := mul_mem (inv_mem (mul_mem dj i1)) hg
    rwa [inv_mul_cancel_left] at this
  refine ⟨j, fun σ hσ => ?_, ?_⟩
  · have a : n * σ * n⁻¹ ∈ Ine P := by simpa using WeilDeligneTheory.conj_Ine (inv_mem n1) hσ
    have c1 : n * σ * n⁻¹ * σ⁻¹ ∈ Gal N' := by
      have := hn σ n⁻¹ (inv_mem hn')
      simpa [mul_assoc] using mul_mem hn' this
    have c2 : τ (n * σ * n⁻¹) = τ σ := by
      have e := h1 _ (mul_mem a (inv_mem hσ)) _ hσ
      rw [inv_mul_cancel_right, h3 _ (Subgroup.mem_inf.2 ⟨mul_mem a (inv_mem hσ), Gal_anti lN c1⟩), one_mul] at e
      exact e
    have c3 : τ (i * (n * σ * n⁻¹) * i⁻¹) = τ (n * σ * n⁻¹) := by
      have x := h1 _ (mul_mem hi.1 a) _ (inv_mem hi.1)
      have y := h1 _ hi.1 _ a
      have z := h1 _ hi.1 _ (inv_mem hi.1)
      rw [mul_inv_cancel, WeilDeligneTheory.hom_one h1] at z
      rw [x, y, mul_comm (τ i), mul_assoc, ← z, mul_one]
    have c4 := frob_act hP hs hτ hφ hd j _ (show i * (n * σ * n⁻¹) * i⁻¹ ∈ Ine P from
      mul_mem (mul_mem hi.1 a) (inv_mem hi.1))
    rw [c3, c2] at c4
    rw [← c4]
    simp only [mul_inv_rev, mul_assoc]
  · have : (φ ^ j)⁻¹ * (φ ^ j * i * n) = i * n := by group
    rw [this]
    exact mul_mem (hu hi) (Gal_anti lM hn')

end hs
end PolarisedDeformation
end
end
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField

noncomputable section
namespace PolarisedDeformation
namespace hs

lemma hpw {A : Type} [Group A] {H : Subgroup G} {ξ : G → A} (h : IsHom H ξ) {g : G} (hg : g ∈ H) (j : ℕ) :
    ξ (g ^ j) = ξ g ^ j := by
  induction j with
  | zero => simpa using WeilDeligneTheory.hom_one h
  | succ j ih => rw [pow_succ, h _ (pow_mem hg j) _ hg, ih, pow_succ]

lemma hinv {A : Type} [Group A] {H : Subgroup G} {ξ : G → A} (h : IsHom H ξ) {g : G} (hg : g ∈ H) :
    ξ g⁻¹ = (ξ g)⁻¹ := by
  have := h _ hg _ (inv_mem hg)
  rw [mul_inv_cancel, WeilDeligneTheory.hom_one h] at this
  exact eq_inv_of_mul_eq_one_right this.symm

lemma hconj {A : Type} [CommGroup A] {H : Subgroup G} {ξ : G → A} (h : IsHom H ξ) {u z : G} (hu : u ∈ H)
    (hz : z ∈ H) : ξ (u * z * u⁻¹) = ξ z := by
  rw [h _ (mul_mem hu hz) _ (inv_mem hu), h _ hu _ hz, hinv h hu]
  simp

lemma multiplicative_zmod_exists_pow_eq {m : ℕ} [Fact m.Prime] {x : Multiplicative (ZMod m)} (hx : x ≠ 1) (y : Multiplicative (ZMod m)) :
    ∃ k : ℕ, x ^ k = y := by
  refine ⟨(Multiplicative.toAdd y * (Multiplicative.toAdd x)⁻¹).val, ?_⟩
  have h0 : Multiplicative.toAdd x ≠ 0 := fun e => hx (Multiplicative.toAdd.injective e)
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ h0, mul_one]

variable {l : ℕ} [Fact l.Prime]

lemma units_pow_eq_pow_of_modEq {s : ℕ} {x : (Ol l)ˣ} (h : x ^ s = 1) {a b : ℕ} (e : a ≡ b [MOD s]) : x ^ a = x ^ b := by
  rw [pow_eq_pow_mod a h, pow_eq_pow_mod b h, e]

variable {m s : ℕ} {K M : Fld} {P : Ideal Zb}

theorem tch (ι : Ql l ≃+* ℂ) [NumberField K] (st : Step m K M) {ϑ : G → ℂˣ} (hP : P.IsMaximal) (hD : Dec P ≤ Gal K)
    (hs : s.Prime) (tm : Tm K P s ϑ) (cop : s.Coprime (GaloisComparison.qq K P)) (ord : orderOf (GaloisComparison.qq K P : ZMod s) = m)
    (hu : Ine P ⊓ Gal K ≤ Gal M) (hn : ∃ g ∈ loc K P, g ∉ Gal M) {σ : Fin m → G} (σ1 : ∀ j, σ j ∈ Gal K)
    (σ2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M) :
    da.Nsp K M P ∧ (∃ φ, IsFrob K P φ ∧ φ ∉ Gal M) ∧ ∃ ψ : G → (Ol l)ˣ, IsRep (loc M P) (c1 ψ) ∧
      ∀ θ₀ : G → (Ol l)ˣ, IsHom (Gal M) θ₀ → (∀ g ∈ Ine P ⊓ Gal M, θ₀ g = ψ g) →
        (∀ h ∈ Ine P ⊓ Gal M, θ₀ h ^ s = 1) ∧
        (∀ g ∈ loc K P, g ∉ Gal M → ∃ h ∈ Ine P ⊓ Gal M, θ₀ (g⁻¹ * h * g) ≠ θ₀ h) ∧
        Multiset.Rel (fun ξ ξ' => ∀ g ∈ Ine P ⊓ Gal K, ξ g = ξ' g)
          (Finset.univ.val.map fun j g => ι ((θ₀ ((σ j)⁻¹ * g * σ j) : Ol l) : Ql l))
          (charPowerOrbit m (GaloisComparison.qq K P) ϑ) := by
  have := hP
  haveI : Fact s.Prime := ⟨hs⟩
  have fM : FiniteDimensional ℚ M := st.2.1.1.fd
  have hm : m.Prime := st.2.2.1
  haveI : Fact m.Prime := ⟨hm⟩
  haveI : NeZero m := ⟨hm.ne_zero⟩
  obtain ⟨τ, hτ, hι⟩ := tau ι hD hs tm
  have sP : (s : Zb) ∉ P := fun h => hs.one_lt.ne' (Nat.Coprime.eq_one_of_dvd cop (hi.prime_dvd_qq₂ hP hs h))
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  obtain ⟨φ₁, hφ₁⟩ := WeilDeligneTheory.ex_frob M P
  obtain ⟨Ξ, hΞ, hk⟩ := st_xi st
  have φK : φ ∈ Gal K := (WeilDeligneTheory.frob_loc hφ).2
  have φD : φ ∈ Dec P := (WeilDeligneTheory.frob_loc hφ).1
  have A := fun {g : G} (hg : g ∈ Dec P) => act hP st hD sP hτ hφ hu hg
  have iK : ∀ {g}, g ∈ Ine P → g ∈ Gal M := fun h => hu (Subgroup.mem_inf.2 ⟨h, hD (Ine_le_Dec _ h)⟩)
  have phN : φ ∉ Gal M := fun c => by
    obtain ⟨g, hg, gn⟩ := hn
    obtain ⟨j, -, b⟩ := A (Subgroup.mem_inf.1 hg).1
    exact gn (by simpa using mul_mem (pow_mem c j) b)
  have X1 : Ξ φ ≠ 1 := fun e => phN ((hk _ φK).1 e)
  have ho : orderOf (Ξ φ) = m := orderOf_eq_prime (multiplicative_zmod_pow_eq_one₄ _) X1
  have pj : ∀ j : ℕ, φ ^ j ∈ Gal M ↔ m ∣ j := fun j => by
    rw [← hk _ (pow_mem φK j), hpw hΞ φK]
    refine ⟨fun e => ?_, fun ⟨c, e⟩ => by rw [e, pow_mul, multiplicative_zmod_pow_eq_one₄, one_pow]⟩
    have := orderOf_dvd_of_pow_eq_one e
    rwa [ho] at this
  have qz : ∀ j : ℕ, GaloisComparison.qq K P ^ j ≡ 1 [MOD s] ↔ m ∣ j := fun j => by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, ← ord, orderOf_dvd_iff_pow_eq_one]
  obtain ⟨f1, f2⟩ := Subgroup.mem_inf.1 (WeilDeligneTheory.frob_loc hφ₁)
  have hA : ∀ x ∈ Ine P ⊓ Gal M, τ (φ₁ * x * φ₁⁻¹) = 1 * τ x * 1⁻¹ := fun x hx => by
    obtain ⟨j, a, b⟩ := A f1
    have d : m ∣ j := (pj j).1 (by
      have := mul_mem f2 (inv_mem b)
      simpa using this)
    rw [a x (Subgroup.mem_inf.1 hx).1, units_pow_eq_pow_of_modEq (hτ.2.1 x) ((qz j).2 d)]
    simp
  have hq : (GaloisComparison.qq M P : Zb) ∈ P := by
    obtain ⟨p, hp, hpP⟩ := ke.prime_mem fM hP
    obtain ⟨c, e⟩ := hi.prime_dvd_qq₂ (k := M) hP hp hpP
    rw [e]
    push_cast
    exact Ideal.mul_mem_right _ _ hpP
  obtain ⟨N, fN, hN⟩ := hτ.2.2.2
  haveI := fN
  obtain ⟨ρ, r1, -, r3, N', _, r4⟩ := WeilDeligneTheory.exists_ext (k := M) hq hφ₁ (A := (1 : (Ol l)ˣ)) (f := τ)
    (fun a ha b hb => hτ.1 a (Subgroup.mem_inf.1 ha).1 b (Subgroup.mem_inf.1 hb).1) hA one_pos (one_pow 1) N
    (fun x hx h => hN x (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hx).1, h⟩))
  have nsp : da.Nsp K M P := fun g hg => by
    obtain ⟨k, e⟩ := multiplicative_zmod_exists_pow_eq X1 (Ξ g)
    refine ⟨φ ^ k, pow_mem (WeilDeligneTheory.frob_loc hφ) k, (hk _ (mul_mem (inv_mem hg) (pow_mem φK k))).1 ?_⟩
    rw [hΞ _ (inv_mem hg) _ (pow_mem φK k), hinv hΞ hg, hpw hΞ φK, e, inv_mul_cancel]
  refine ⟨nsp, ⟨φ, hφ, phN⟩, ρ, hf.c1_rep r1 (WeilDeligneTheory.cont_of_lc N' fun a ha b hb e => ?_), fun θ₀ h0 h1 => ?_⟩
  · have := r1 a ha _ (mul_mem (inv_mem ha) hb)
    rw [mul_inv_cancel_left, r4 _ (mul_mem (inv_mem ha) hb) e, mul_one] at this
    rw [this]
  have iM : ∀ {g}, g ∈ Ine P → g ∈ Ine P ⊓ Gal M := fun h => Subgroup.mem_inf.2 ⟨h, iK h⟩
  have e0 : ∀ g ∈ Ine P, θ₀ g = τ g := fun g h => by rw [h1 g (iM h), r3 g (iM h)]
  refine ⟨fun h hh => by rw [e0 h (Subgroup.mem_inf.1 hh).1]; exact hτ.2.1 h, fun g hg gn => ?_, ?_⟩
  · obtain ⟨g1, -⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨j, a, b⟩ := A (inv_mem g1)
    have nj : ¬ m ∣ j := fun d => gn (by
      have c : g⁻¹ ∈ Gal M := by simpa using mul_mem ((pj j).2 d) b
      simpa using inv_mem c)
    obtain ⟨σ₀, hσ₀, n₀⟩ := hτ.2.2.1
    refine ⟨σ₀, iM hσ₀, fun e => nj ((qz j).1 ?_)⟩
    have c0 : g⁻¹ * σ₀ * g ∈ Ine P := WeilDeligneTheory.conj_Ine g1 hσ₀
    rw [e0 _ c0, e0 _ hσ₀] at e
    have a' := a σ₀ hσ₀
    rw [inv_inv, e] at a'
    have o : orderOf (τ σ₀) = s := orderOf_eq_prime (hτ.2.1 _) n₀
    have := pow_eq_pow_iff_modEq.1 (show τ σ₀ ^ (GaloisComparison.qq K P ^ j) = τ σ₀ ^ 1 by rw [pow_one]; exact a'.symm)
    rwa [o] at this
  have key : ∀ j : Fin m, ∃ κ : ℕ, κ < m ∧ (∀ g ∈ Ine P ⊓ Gal K, ι ((θ₀ ((σ j)⁻¹ * g * σ j) : Ol l) : Ql l) =
      ((ϑ g ^ GaloisComparison.qq K P ^ κ : ℂˣ) : ℂ)) ∧ (Ξ (σ j))⁻¹ = Ξ φ ^ κ := fun j => by
    obtain ⟨h, hh, u⟩ := nsp (σ j) (σ1 j)
    obtain ⟨h1', h2'⟩ := Subgroup.mem_inf.1 hh
    obtain ⟨j', a, b⟩ := A (inv_mem h1')
    refine ⟨j' % m, Nat.mod_lt _ hm.pos, fun g hg => ?_, ?_⟩
    · obtain ⟨g1, -⟩ := Subgroup.mem_inf.1 hg
      have c0 : h⁻¹ * g * h ∈ Ine P := WeilDeligneTheory.conj_Ine h1' g1
      have e1 : (σ j)⁻¹ * g * σ j = ((σ j)⁻¹ * h) * (h⁻¹ * g * h) * ((σ j)⁻¹ * h)⁻¹ := by group
      have a' := a g g1
      rw [inv_inv] at a'
      rw [e1, hconj h0 u (iK c0), e0 _ c0, a']
      have e2 : GaloisComparison.qq K P ^ j' ≡ GaloisComparison.qq K P ^ (j' % m) [MOD s] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow,
          pow_eq_pow_mod j' (show (GaloisComparison.qq K P : ZMod s) ^ m = 1 by rw [← ord]; exact pow_orderOf_eq_one _)]
      rw [units_pow_eq_pow_of_modEq (hτ.2.1 g) e2]
      simp only [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, map_pow, hι g g1]
    · have u1 := (hk _ (mul_mem (inv_mem (σ1 j)) h2')).2 u
      rw [hΞ _ (inv_mem (σ1 j)) _ h2', hinv hΞ (σ1 j)] at u1
      have u2 := (hk _ (mul_mem (inv_mem (pow_mem φK j')) (inv_mem h2'))).2 b
      rw [hΞ _ (inv_mem (pow_mem φK j')) _ (inv_mem h2'), hinv hΞ (pow_mem φK j'), hinv hΞ h2', hpw hΞ φK] at u2
      rw [← pow_eq_pow_mod j' (multiplicative_zmod_pow_eq_one₄ _)]
      have e3 : Ξ h = Ξ (σ j) := (inv_mul_eq_one.1 u1).symm
      rw [e3] at u2
      exact (inv_mul_eq_one.1 u2).symm
  choose κ k1 k2 k3 using key
  have inj : Function.Injective κ := fun a b e => by
    have e1 : Ξ (σ a) = Ξ (σ b) := inv_injective ((k3 a).trans (by rw [e, k3 b]))
    have c : (σ b)⁻¹ * σ a ∈ Gal M := (hk _ (mul_mem (inv_mem (σ1 b)) (σ1 a))).1 (by
      rw [hΞ _ (inv_mem (σ1 b)) _ (σ1 a), hinv hΞ (σ1 b), e1, inv_mul_cancel])
    exact (σ2 _ (σ1 a)).unique (by simp) c
  unfold charPowerOrbit
  exact rel_perm _ _ _ κ k1 inj fun j g hg => k2 j g hg

end hs
end PolarisedDeformation
end
end
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField

noncomputable section
namespace PolarisedDeformation
namespace hs

def vz {m : ℕ} (x : Multiplicative (ZMod m)) : ℕ := (Multiplicative.toAdd x).val
lemma vz_lt_modulus {m : ℕ} [NeZero m] (x : Multiplicative (ZMod m)) : vz x < m := ZMod.val_lt _
lemma vz_injective {m : ℕ} [NeZero m] {x y : Multiplicative (ZMod m)} (h : vz x = vz y) : x = y :=
  Multiplicative.toAdd.injective (ZMod.val_injective m h)

lemma map_range {m : ℕ} (f : Fin m → ℕ) (hk : ∀ j, f j < m) (inj : Function.Injective f) :
    Finset.univ.val.map f = Multiset.range m := by
  have e : Finset.univ.image f = Finset.range m :=
    Finset.eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (hk j)) (by simp [Finset.card_image_of_injective _ inj])
  have : Multiset.range m = (Finset.range m).val := rfl
  rw [this, ← e, Finset.image_val_of_injOn inj.injOn]

structure WeightSetting (m : ℕ) (K M : Fld) (Ξ : G → Multiplicative (ZMod m)) (c : G) : Prop where
  hom : IsHom (Gal K) Ξ
  ker : ∀ g ∈ Gal K, Ξ g = 1 ↔ g ∈ Gal M
  cF : c ∈ Gal (kp M)
  cM : c ∉ Gal M
  cP : c ∈ Gal (kp K)
  cK : c ∉ Gal K
  sq : c * c = 1
  le : Gal M ≤ Gal K
  lF : Gal M ≤ Gal (kp M)
  lK : Gal K ≤ Gal (kp K)
  twoM : ∀ g ∈ Gal (kp M), ∀ h ∈ Gal (kp M), g ∉ Gal M → h ∉ Gal M → g * h ∈ Gal M
  twoK : ∀ g ∈ Gal (kp K), ∀ h ∈ Gal (kp K), g ∉ Gal K → h ∉ Gal K → g * h ∈ Gal K
  cen : ∀ g ∈ Gal K, c * (g * c * g⁻¹) ∈ Gal M

def bw (m : ℕ) (K : Fld) (Ξ : G → Multiplicative (ZMod m)) (c g : G) : ℕ :=
  if g ∈ Gal K then vz (Ξ g) else m - 1 - vz (Ξ (g * c))

variable {m : ℕ} {K M : Fld} {Ξ : G → Multiplicative (ZMod m)} {c : G}

namespace WeightSetting
variable (w : WeightSetting m K M Ξ c)
include w

lemma kl {h x : G} (hh : h ∈ Gal M) (hx : x ∈ Gal K) : Ξ (h * x) = Ξ x := by
  rw [w.hom _ (w.le hh) _ hx, (w.ker _ (w.le hh)).2 hh, one_mul]
lemma kr {h x : G} (hh : h ∈ Gal M) (hx : x ∈ Gal K) : Ξ (x * h) = Ξ x := by
  rw [w.hom _ hx _ (w.le hh), (w.ker _ (w.le hh)).2 hh, mul_one]
lemma cc {g : G} (hg : g ∈ Gal K) : c * g * c ∈ Gal K ∧ Ξ (c * g * c) = Ξ g := by
  have y := w.cen g hg
  have e : c * g * c = (c * (g * c * g⁻¹)) * g := by group
  rw [e]
  exact ⟨mul_mem (w.le y) hg, w.kl y hg⟩
lemma cn {d : G} (hd : d ∈ Gal M) : c * d * c ∈ Gal M := by
  have h1 : c * d ∉ Gal M := fun h => w.cM (by simpa using mul_mem h (inv_mem hd))
  exact w.twoM _ (mul_mem w.cF (w.lF hd)) _ w.cF h1 w.cM
lemma nK {g : G} (hg : g ∈ Gal (kp K)) (hn : g ∉ Gal K) : g * c ∈ Gal K := w.twoK _ hg _ w.cP hn w.cK
lemma mul_conj_not_mem {g : G} (hg : g ∈ Gal K) : g * c ∉ Gal K := fun h => w.cK (by simpa using mul_mem (inv_mem hg) h)

lemma bw_of_mem_gal {g : G} (hg : g ∈ Gal K) : bw m K Ξ c g = vz (Ξ g) := if_pos hg
lemma bw_of_notMem_gal {g : G} (hg : g ∉ Gal K) : bw m K Ξ c g = m - 1 - vz (Ξ (g * c)) := if_neg hg

lemma bw_mul_left {h g : G} (hh : h ∈ Gal M) (hg : g ∈ Gal (kp K)) : bw m K Ξ c (h * g) = bw m K Ξ c g := by
  by_cases x : g ∈ Gal K
  · rw [w.bw_of_mem_gal (mul_mem (w.le hh) x), w.bw_of_mem_gal x, w.kl hh x]
  · rw [w.bw_of_notMem_gal (fun y => x (by simpa using mul_mem (inv_mem (w.le hh)) y)), w.bw_of_notMem_gal x, mul_assoc,
      w.kl hh (w.nK hg x)]

lemma bw_mul_right {d g : G} (hd : d ∈ Gal M) (hg : g ∈ Gal (kp K)) : bw m K Ξ c (g * d) = bw m K Ξ c g := by
  by_cases x : g ∈ Gal K
  · rw [w.bw_of_mem_gal (mul_mem x (w.le hd)), w.bw_of_mem_gal x, w.kr hd x]
  · have e : g * d * c = g * c * (c * d * c) := by
      have := w.sq
      calc g * d * c = g * (c * c) * d * c := by rw [this, mul_one]
        _ = _ := by group
    rw [w.bw_of_notMem_gal (fun y => x (by simpa using mul_mem y (inv_mem (w.le hd)))), w.bw_of_notMem_gal x, e,
      w.kr (w.cn hd) (w.nK hg x)]

lemma bw_mul_add_bw_eq_pred [NeZero m] {c' g : G} (h1 : c' ∈ Gal (kp M)) (h2 : c' ∉ Gal M) (hg : g ∈ Gal (kp K)) :
    c' * g ∈ Gal (kp K) ∧ bw m K Ξ c (c' * g) + bw m K Ξ c g = m - 1 := by
  have y : c' * c ∈ Gal M := w.twoM _ h1 _ w.cF h2 w.cM
  have sq := w.sq
  have ec : c' = c' * c * c := by rw [mul_assoc, sq, mul_one]
  have cK' : c' ∉ Gal K := fun h => w.cK (by simpa using mul_mem (inv_mem h) (w.le y))
  have cP' : c' ∈ Gal (kp K) := by
    rw [ec]; exact mul_mem (w.lK (w.le y)) w.cP
  refine ⟨mul_mem cP' hg, ?_⟩
  have vm : ∀ x : Multiplicative (ZMod m), vz x ≤ m - 1 := fun x => Nat.le_sub_one_of_lt (vz_lt_modulus x)
  by_cases x : g ∈ Gal K
  · have n1 : c' * g ∉ Gal K := fun h => cK' (by simpa using mul_mem h (inv_mem x))
    have e : c' * g * c = (c' * c) * (c * g * c) := by
      calc c' * g * c = c' * (c * c) * g * c := by rw [sq, mul_one]
        _ = _ := by group
    rw [w.bw_of_notMem_gal n1, w.bw_of_mem_gal x, e, w.kl y (w.cc x).1, (w.cc x).2]
    have := vm (Ξ g)
    omega
  · have n1 : c' * g ∈ Gal K := w.twoK _ cP' _ hg cK' x
    have gc := w.nK hg x
    have e : c' * g = (c' * c) * (c * (g * c) * c) := by
      calc c' * g = c' * (c * c) * g * (c * c) := by rw [sq, mul_one, mul_one]
        _ = _ := by group
    rw [w.bw_of_mem_gal n1, w.bw_of_notMem_gal x, e, w.kl y (w.cc gc).1, (w.cc gc).2]
    have := vm (Ξ (g * c))
    omega

lemma map_bw_eq_range [NeZero m] {σ : Fin m → G} (σ1 : ∀ j, σ j ∈ Gal K)
    (σ2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M) {g : G} (hg : g ∈ Gal (kp K)) :
    Finset.univ.val.map (fun j => bw m K Ξ c ((σ j)⁻¹ * g)) = Multiset.range m := by
  have ij : ∀ a b, Ξ (σ a) = Ξ (σ b) → a = b := fun a b e => by
    have u : (σ b)⁻¹ * σ a ∈ Gal M := (w.ker _ (mul_mem (inv_mem (σ1 b)) (σ1 a))).1 (by
      rw [w.hom _ (inv_mem (σ1 b)) _ (σ1 a), hinv w.hom (σ1 b), e, inv_mul_cancel])
    exact (σ2 _ (σ1 a)).unique (by simp) u
  have vm : ∀ x : Multiplicative (ZMod m), vz x ≤ m - 1 := fun x => Nat.le_sub_one_of_lt (vz_lt_modulus x)
  have pm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases x : g ∈ Gal K
  · have e : ∀ j, bw m K Ξ c ((σ j)⁻¹ * g) = vz ((Ξ (σ j))⁻¹ * Ξ g) := fun j => by
      rw [w.bw_of_mem_gal (mul_mem (inv_mem (σ1 j)) x), w.hom _ (inv_mem (σ1 j)) _ x, hinv w.hom (σ1 j)]
    refine map_range _ (fun j => by rw [e]; exact vz_lt_modulus _) fun a b h => ij a b ?_
    simp only [e] at h
    exact inv_injective (mul_right_cancel (vz_injective h))
  · have gc := w.nK hg x
    have n1 : ∀ j, (σ j)⁻¹ * g ∉ Gal K := fun j h => x (by simpa using mul_mem (σ1 j) h)
    have e : ∀ j, bw m K Ξ c ((σ j)⁻¹ * g) = m - 1 - vz ((Ξ (σ j))⁻¹ * Ξ (g * c)) := fun j => by
      rw [w.bw_of_notMem_gal (n1 j), mul_assoc, w.hom _ (inv_mem (σ1 j)) _ gc, hinv w.hom (σ1 j)]
    refine map_range _ (fun j => by rw [e]; omega) fun a b h => ij a b ?_
    simp only [e] at h
    have h2 := vm ((Ξ (σ a))⁻¹ * Ξ (g * c))
    have h3 := vm ((Ξ (σ b))⁻¹ * Ξ (g * c))
    have h4 : vz ((Ξ (σ a))⁻¹ * Ξ (g * c)) = vz ((Ξ (σ b))⁻¹ * Ξ (g * c)) := by omega
    exact inv_injective (mul_right_cancel (vz_injective h4))

end WeightSetting

lemma wd_of (st : Step m K M) : ∃ (Ξ : G → Multiplicative (ZMod m)) (c : G), WeightSetting m K M Ξ c := by
  obtain ⟨Ξ, hΞ, hk⟩ := st_xi st
  obtain ⟨c, hc⟩ := ke.conj_ex
  have cj : ∀ g : G, GreenbergWilesCohomology.Conj (g * c * g⁻¹) := fun g => by
    obtain ⟨φ, hφ⟩ := hc
    refine ⟨φ.comp ((g⁻¹ : G) : Qb →+* Qb), fun x => ?_⟩
    have e : (g⁻¹ : G) ((g * c * g⁻¹) x) = c ((g⁻¹ : G) x) := by
      rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, show g⁻¹ * (g * c * g⁻¹) = c * g⁻¹ by group]
    show φ ((g⁻¹ : G) ((g * c * g⁻¹) x)) = (starRingEnd ℂ) (φ ((g⁻¹ : G) x))
    rw [e, hφ]
  refine ⟨Ξ, c, hΞ, hk, kb.conj_mem hc, st.2.1.1.cx c hc, kb.conj_mem hc, st.1.1.cx c hc, hf.conj_sq hc,
    Gal_anti st.2.2.2.1, Gal_anti inf_le_left, Gal_anti inf_le_left, st.2.1.1.two, st.1.1.two, fun g _ => ?_⟩
  exact st.2.1.1.two _ (kb.conj_mem hc) _ (kb.conj_mem (cj g)) (st.2.1.1.cx c hc) (st.2.1.1.cx _ (cj g))

theorem exists_weights₂ [NeZero m] (w : WeightSetting m K M Ξ c) {l : ℕ} (fK : FiniteDimensional ℚ (kp K)) (hl : l.Prime)
    (hd : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → Dec Q ≤ Gal M) {σ : Fin m → G} (σ1 : ∀ j, σ j ∈ Gal K)
    (σ2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M) :
    ∃ a : Ideal Zb → ℕ, ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → (∀ h ∈ Gal M, a (h • Q) = a Q) ∧
      (∀ c' ∈ Gal (kp M), c' ∉ Gal M → a (c' • Q) + a Q = m - 1) ∧
      Finset.univ.val.map (fun j => a ((σ j)⁻¹ • Q)) = Multiset.range m := by
  obtain ⟨T₀, -, hT, hTD, hcov⟩ := ke.exists_representatives_superset_subset {Q | Q.IsMaximal ∧ (l : Zb) ∈ Q} (kp K) {l} ∅ fK
    (fun P hP => ⟨hP.1, fun off => off l (by simp) hl hP.2⟩) ⟨by simp, by simp⟩ (by simp)
  have ex : ∀ Q : Ideal Zb, ∃ (R : Ideal Zb) (g : G), Q.IsMaximal → (l : Zb) ∈ Q →
      R ∈ T₀ ∧ g ∈ Gal (kp K) ∧ Q = g • R := fun Q => by
    by_cases h : Q.IsMaximal ∧ (l : Zb) ∈ Q
    · have := hcov Q h
      simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at this
      obtain ⟨R, hR, g, hg, e⟩ := this
      exact ⟨R, g, fun _ _ => ⟨hR, hg, e⟩⟩
    · exact ⟨⊥, 1, fun a b => (h ⟨a, b⟩).elim⟩
  choose R g hRg using ex
  let a : Ideal Zb → ℕ := fun Q => bw m K Ξ c (g Q)
  have star : ∀ R₀ ∈ T₀, ∀ x ∈ Gal (kp K), a (x • R₀) = bw m K Ξ c x := fun R₀ hR x hx => by
    obtain ⟨mx, lx⟩ := hTD R₀ hR
    obtain ⟨r1, g1, e⟩ := hRg (x • R₀) (WeilDeligneTheory.max_smul x mx) ((Same.nat ⟨x, hx, rfl⟩ lx))
    have eR := hT.2 _ r1 _ hR ⟨x⁻¹ * g (x • R₀), mul_mem (inv_mem hx) g1, by rw [mul_smul, ← e, inv_smul_smul]⟩
    rw [eR] at e
    have d : x⁻¹ * g (x • R₀) ∈ Dec R₀ := by
      show (x⁻¹ * g (x • R₀)) • R₀ = R₀
      rw [mul_smul, ← e, inv_smul_smul]
    have dM := hd R₀ mx lx d
    show bw m K Ξ c (g (x • R₀)) = bw m K Ξ c x
    have e2 : g (x • R₀) = x * (x⁻¹ * g (x • R₀)) := by group
    rw [e2, w.bw_mul_right dM hx]
  refine ⟨a, fun Q mQ lQ => ?_⟩
  obtain ⟨r1, g1, e⟩ := hRg Q mQ lQ
  have gen : ∀ y ∈ Gal (kp K), a (y • Q) = bw m K Ξ c (y * g Q) := fun y hy => by
    have e3 : y • Q = (y * g Q) • R Q := by rw [mul_smul, ← e]
    rw [e3]
    exact star _ r1 _ (mul_mem hy g1)
  refine ⟨fun h hh => ?_, fun c' h1 h2 => ?_, ?_⟩
  · rw [gen h (w.lK (w.le hh)), w.bw_mul_left hh g1]
  · have t := w.bw_mul_add_bw_eq_pred h1 h2 g1
    have cP : c' ∈ Gal (kp K) := by simpa using mul_mem t.1 (inv_mem g1)
    rw [gen c' cP]
    exact t.2
  · have e4 : (fun j => a ((σ j)⁻¹ • Q)) = fun j => bw m K Ξ c ((σ j)⁻¹ * g Q) :=
      funext fun j => gen _ (inv_mem (w.lK (σ1 j)))
    rw [e4]
    exact w.map_bw_eq_range σ1 σ2 g1

end hs
end PolarisedDeformation
end
end
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField

noncomputable section
namespace PolarisedDeformation
namespace hs

lemma sup_eq {M E₀ : Fld} (hM : Fd M) (hE : ImaginaryQuadratic E₀) (hle : E₀ ≤ M) : kp M ⊔ E₀ = M := by
  have cm := hM.1
  obtain ⟨-, -, -, c1, ⟨c, hc⟩, -, -, -⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cmf (kp M) E₀ cm.tr hE
  refine le_antisymm (sup_le cm.le hle) fun a ha => mem_of_fixed fun g hg => ?_
  obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg
  by_cases gk : g ∈ Gal M
  · exact mem_Gal.1 gk a ha
  · exfalso
    have := cm.two g g1 c (kb.conj_mem hc) gk (cm.cx c hc)
    exact (c1 c hc).2.1 (by simpa using mul_mem (inv_mem g2) (Gal_anti hle this))

lemma reps {m : ℕ} {K M : Fld} (st : Step m K M) :
    ∃ σ : Fin m → G, (∀ j, σ j ∈ Gal K) ∧ ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M := by
  obtain ⟨ξ, hξ, hk, s₀, hs, e⟩ := st.2.2.2.2.1
  haveI : NeZero m := ⟨st.2.2.1.ne_zero⟩
  have key : ∀ g ∈ Gal K, ∀ j : Fin m, (s₀ ^ j.val)⁻¹ * g ∈ Gal M ↔
      (Multiplicative.toAdd (ξ g)).val = j.val := fun g hg j => by
    have m1 := pow_mem hs j.val
    rw [← hk _ (mul_mem (inv_mem m1) hg), hξ _ (inv_mem m1) _ hg, hinv hξ m1, hpw hξ hs, e, inv_mul_eq_one,
      ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
    constructor
    · intro h
      rw [← h, toAdd_ofAdd, ZMod.val_natCast_of_lt j.2]
    · intro h
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd, ← h, ZMod.natCast_zmod_val]
  refine ⟨fun j => s₀ ^ j.val, fun j => pow_mem hs _, fun g hg => ?_⟩
  refine ⟨⟨_, ZMod.val_lt (Multiplicative.toAdd (ξ g))⟩, (key g hg _).2 rfl, fun j hj => Fin.ext ?_⟩
  exact ((key g hg j).1 hj).symm

variable {l : ℕ} [Fact l.Prime] {k : Fld} {P : Ideal Zb}

lemma coe_integralCyclotomic_zpow₂ (c : ℤ) (g : G) : ((WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ c : (Ol l)ˣ) : Ol l).1 = eps l g ^ c := by
  have h : WeilDeligneTheory.A.uq l (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ c) = WeilDeligneTheory.A.uq l (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g) ^ c := map_zpow _ _ _
  rw [← WeilDeligneTheory.A.coe_integralUnit_inclusion, h, Units.val_zpow_eq_zpow_val, WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter]

lemma crystalline_deRham_cyclotomic_zpow (t : LocalLiftingRing.At l k P) (a : ℤ) : IsRep (loc k P) (c1 fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-a)) ∧
    PadicHodge.D.cris 1 l k P (c1 fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-a)) ∧
    PadicHodge.D.dR 1 l k P (c1 fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-a)) fun _ => {a} := by
  have r : IsRep (loc k P) (c1 fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-a)) := WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (WeilDeligneTheory.A.isWeilCharacter_zpow WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter (-a))
  refine (K.sim l 1 1 k P _ _ t r r).2.2.2.2.2.1 a _ fun g => ?_
  show eps l g ^ a * ((WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-a) : (Ol l)ˣ) : Ol l).1 = 1
  rw [coe_integralCyclotomic_zpow₂, ← zpow_add₀ (AutomorphicRepresentationsGL.eps_ne g)]
  simp

lemma deRham_of_eq_cyclotomic_zpow_on_inertia {θ : G → (Ol l)ˣ} (t : LocalLiftingRing.At l k P) (r : IsRep (loc k P) (c1 θ)) (a : ℤ)
    (e : ∀ g ∈ Ine P ⊓ Gal k, θ g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-a)) : PadicHodge.deRhamWithHodgeTateWeights 1 l k P (c1 θ) fun _ => {a} := by
  have hL := PadicHodge.local_admissibility_laws l
  have hX := PadicHodge.trans l
  obtain ⟨r', -, d⟩ := crystalline_deRham_cyclotomic_zpow (l := l) t a
  refine PadicHodge.dR_of_forall_deR_hasHT t fun j hj => ?_
  have ra := (hX.rep 1 P j k _ hj t.1).1 r
  have rb := (hX.rep 1 P j k _ hj t.1).1 r'
  have dj := d.2 j hj
  rw [PadicHodge.pullback_diagonal] at ra rb dj ⊢
  have u := PadicHodge.unr_tw hL ra rb fun g hg dg => by
    show Units.map _ _ = Units.map _ _
    rw [e _ (Subgroup.mem_inf.2 ⟨(hX.ine P j g hj).2 dg, hg.2⟩)]
  exact ⟨u.2.1 dj.1, (u.2.2 (hL.hodgeTateOfDeRham _ _ _ dj.1)).2 _ _ dj.2⟩

lemma ind_conj {j : Qb →+* Ql l} (h : PadicHodge.Ind j P) (σ : G) : PadicHodge.Ind (j.comp (σ : Qb →+* Qb)) (σ⁻¹ • P) := fun x => by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  exact h (σ • x)

lemma map_range_eq_progression {m : ℕ} (hm : Odd m) :
    (Multiset.range m).map (fun n : ℕ => ((hf m - (n : ℤ) : ℤ) : ℂ)) = apM m 1 := by
  obtain ⟨h, rfl⟩ := hm
  have hh : hf (2 * h + 1) = h := by simp [hf]
  have e1 : Multiset.range (2 * h + 1) =
      (Finset.univ : Finset (Fin (2 * h + 1))).val.map fun j => j.val := (map_range _ (fun j => j.2) Fin.val_injective).symm
  have e2 : (Multiset.range (2 * h + 1)).map (fun n => 2 * h - n) = Multiset.range (2 * h + 1) := by
    have e3 := map_range (fun j : Fin (2 * h + 1) => 2 * h - j.val) (fun j => by omega) (fun a b e => Fin.ext (by
      have := a.2; have := b.2; simp only at e; omega))
    conv_lhs => rw [e1, Multiset.map_map]
    exact e3
  rw [apM]
  conv_lhs => rw [← e2, Multiset.map_map]
  refine Multiset.map_congr rfl fun i hi => ?_
  have hi' : i < 2 * h + 1 := Multiset.mem_range.1 hi
  simp only [Function.comp, hh]
  rw [show ((h : ℤ) - ((2 * h - i : ℕ) : ℤ)) = (i : ℤ) - h by omega]
  push_cast
  ring

end hs
end PolarisedDeformation
end
end
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField

noncomputable section
namespace PolarisedDeformation
namespace hs
variable {l : ℕ} [Fact l.Prime] {M : Fld} {θ₀ : G → (Ol l)ˣ} {R : Ideal Zb} {x : G} {b e : ℤ}

lemma conj_mem_gal_of_cm (cm : CM (kp M) M) {x g : G} (hx : x ∈ Gal (kp M)) (hg : g ∈ Gal M) : x * g * x⁻¹ ∈ Gal M := by
  have lF : Gal M ≤ Gal (kp M) := Gal_anti cm.le
  by_cases h : x ∈ Gal M
  · exact mul_mem (mul_mem h hg) (inv_mem h)
  · have h1 : x * g ∉ Gal M := fun c => h (by simpa using mul_mem c (inv_mem hg))
    exact cm.two _ (mul_mem hx (lF hg)) _ (inv_mem hx) h1 (fun c => h (by simpa using inv_mem c))

lemma integralCyclotomic_conj (x g : G) : WeilDeligneTheory.A.integralCyclotomicCharacter₂ l (x⁻¹ * g * x) = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g := by
  rw [map_mul, map_mul, map_inv, mul_comm _ (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g), mul_assoc]
  simp

lemma th1 (hθ : IsHom (Gal M) θ₀) (hx : x ∈ Gal M) (r : ∀ g ∈ Ine R ⊓ Gal M, θ₀ g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ b) :
    ∀ g ∈ Ine (x • R) ⊓ Gal M, θ₀ g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ b := fun g hg => by
  obtain ⟨g1, g2⟩ := Subgroup.mem_inf.1 hg
  have m1 : x⁻¹ * g * x ∈ Ine R ⊓ Gal M :=
    Subgroup.mem_inf.2 ⟨mem_Ine_smul.1 g1, mul_mem (mul_mem (inv_mem hx) g2) hx⟩
  rw [← WeilDeligneTheory.A.hom_conj hθ hx g2, r _ m1, integralCyclotomic_conj]

lemma th2 (cm : CM (kp M) M) (pol : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ e * (((θ₀ g : Ol l) : Ql l) * ((θ₀ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    (hx : x ∈ Gal (kp M)) (hn : x ∉ Gal M) (r : ∀ g ∈ Ine R ⊓ Gal M, θ₀ g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-b)) :
    ∀ g ∈ Ine (x • R) ⊓ Gal M, θ₀ g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (b - e) := fun g hg => by
  obtain ⟨g1, g2⟩ := Subgroup.mem_inf.1 hg
  have m0 : x⁻¹ * g * x ∈ Gal M := by simpa using conj_mem_gal_of_cm cm (inv_mem hx) g2
  have m1 : x⁻¹ * g * x ∈ Ine R ⊓ Gal M := Subgroup.mem_inf.2 ⟨mem_Ine_smul.1 g1, m0⟩
  have p := pol x hx hn _ m0
  rw [show x * (x⁻¹ * g * x) * x⁻¹ = g by group, r _ m1, coe_integralCyclotomic_zpow₂,
    show eps l (x⁻¹ * g * x) = eps l g by rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, integralCyclotomic_conj, WeilDeligneTheory.A.coe_integralCyclotomicCharacter]] at p
  refine Units.ext (Subtype.ext ?_)
  rw [coe_integralCyclotomic_zpow₂]
  have E : eps l g ≠ 0 := AutomorphicRepresentationsGL.eps_ne g
  have k : eps l g ^ (b - e) * (eps l g ^ e * eps l g ^ (-b)) = 1 := by
    rw [← zpow_add₀ E, ← zpow_add₀ E, show b - e + (e + -b) = 0 by ring, zpow_zero]
  calc ((θ₀ g : Ol l) : Ql l) = (eps l g ^ (b - e) * (eps l g ^ e * eps l g ^ (-b))) * ((θ₀ g : Ol l) : Ql l) := by
        rw [k, one_mul]
    _ = eps l g ^ (b - e) * (eps l g ^ e * (eps l g ^ (-b) * ((θ₀ g : Ol l) : Ql l))) := by ring
    _ = eps l g ^ (b - e) := by rw [p, mul_one]

end hs

theorem hi.seedIn : hi.SeedIn := by
  intro m K _ T s θ hm h2 hK hT hTn hP
  have hS : ∀ P ∈ T, Spl K P := fun P h g hg => (hP P h).1 (Subgroup.mem_inf.1 hg).1
  obtain ⟨M, st, hM⟩ := hs.fld hm hK hT hS
  have cm := st.2.1.1
  have fM := cm.fd
  haveI := CharactersWithLocalConditions.nf M
  haveI : NeZero m := ⟨hm.ne_zero⟩
  obtain ⟨σ, σ1, σ2⟩ := hs.reps st
  obtain ⟨Ξ, c, w⟩ := hs.wd_of st
  have mxT := hT.1
  choose! pr prp prm using fun P (h : P ∈ T) => ke.prime_mem hK.1.fd (mxT P h)
  obtain ⟨l, hl, -, -, big, -, hd⟩ := pick_split (WeilDeligneTheory.chebDen ClassFieldsTheory.chebotarev_holds₂) fM (AutomorphicRepresentationsGL.dens_univ ClassFieldsTheory.chebotarev_holds₂)
    (AutomorphicRepresentationsGL.dens_univ ClassFieldsTheory.chebotarev_holds₂) (T.sup pr)
  haveI : Fact l.Prime := ⟨hl⟩
  have lT : ∀ P ∈ T, (l : Zb) ∉ P := fun P h c => by
    have e := prime_unique (mxT P h).ne_top hl (prp P h) c (prm P h)
    have := Finset.le_sup (f := pr) h
    omega
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨a, ha⟩ := hs.exists_weights₂ w hK.1.tr.1 hl hd σ1 σ2
  have tc := fun P (h : P ∈ T) => hs.tch ι st (mxT P h) (hP P h).1 (hP P h).2.1 (hP P h).2.2.1 (hP P h).2.2.2.1
    (hP P h).2.2.2.2 (hM P h).1 (hM P h).2 σ1 σ2
  choose! Ψ hΨ1 hΨ2 using fun P (h : P ∈ T) => (tc P h).2.2
  obtain ⟨E₀, hE, hle, -⟩ := hK.2.1
  have hle' : E₀ ≤ M := hle.trans st.2.2.2.1
  have eM : kp M ⊔ E₀ = M := hs.sup_eq st.2.1 hE hle'
  obtain ⟨T₁, -, h1R, h1D, h1c⟩ := ke.exists_representatives_superset_subset {Q | Q.IsMaximal ∧ (l : Zb) ∈ Q} (kp M) {l} ∅ cm.tr.1
    (fun P hP => ⟨hP.1, fun off => off l (by simp) hl hP.2⟩) ⟨by simp, by simp⟩ (by simp)
  let I := {P // P ∈ T₁ ∪ T}
  have : Finite I := inferInstance
  let ψ : I → G → (Ol l)ˣ := fun i => if (l : Zb) ∈ i.1 then (fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-(a i.1 : ℤ))) else Ψ i.1
  have sI : ∀ i : I, ((l : Zb) ∈ i.1 → i.1 ∈ T₁) ∧ ((l : Zb) ∉ i.1 → i.1 ∈ T) := fun i => by
    rcases Finset.mem_union.1 i.2 with h | h
    · exact ⟨fun _ => h, fun c => (c (h1D _ h).2).elim⟩
    · exact ⟨fun c => (lT _ h c).elim, fun _ => h⟩
  have mI : ∀ i : I, i.1.IsMaximal := fun i => by
    rcases Finset.mem_union.1 i.2 with h | h
    · exact (h1D _ h).1
    · exact mxT _ h
  have h_m : ∀ i : I, i.1.IsMaximal ∧ SplitAt i.1 (kp M) E₀ := fun i => ⟨mI i, fun g hg => by
    obtain ⟨g1, -⟩ := Subgroup.mem_inf.1 hg
    by_cases h : (l : Zb) ∈ i.1
    · exact Gal_anti hle' (hd _ (mI i) h g1)
    · exact Gal_anti hle ((hP _ ((sI i).2 h)).1 g1)⟩
  have h_d : ∀ i i' : I, Same (kp M) i.1 i'.1 → i = i' := fun i i' e => Subtype.ext (by
    by_cases h : (l : Zb) ∈ i.1
    · exact h1R.2 _ ((sI i).1 h) _ ((sI i').1 (e.nat h)) e
    · have h' : (l : Zb) ∉ i'.1 := fun c => h (e.symm.nat c)
      obtain ⟨g, hg, e'⟩ := e
      exact hT.2 _ ((sI i).2 h) _ ((sI i').2 h') ⟨g, Gal_anti (ke.maximalReal_le_of_le st.2.2.2.1) hg, e'⟩)
  have h_l : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ i : I, Same (kp M) i.1 Q := fun Q mQ lQ => by
    have := h1c Q ⟨mQ, lQ⟩
    simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at this
    obtain ⟨R, hR, e⟩ := this
    exact ⟨⟨R, Finset.mem_union_left _ hR⟩, e⟩
  have h_ψ : ∀ i : I, IsRep (loc (kp M ⊔ E₀) i.1) (WeilDeligneTheory.r1 (ψ i)) ∧
      ((l : Zb) ∈ i.1 → PadicHodge.cris 1 l (kp M ⊔ E₀) i.1 (WeilDeligneTheory.r1 (ψ i))) := fun i => by
    rw [eM]
    by_cases h : (l : Zb) ∈ i.1
    · obtain ⟨r, cr, -⟩ := hs.crystalline_deRham_cyclotomic_zpow (l := l) (k := M) ⟨fM, mI i, h⟩ (a i.1 : ℤ)
      simp only [ψ, if_pos h]
      exact ⟨r, fun _ => cr⟩
    · simp only [ψ, if_neg h]
      exact ⟨hΨ1 _ ((sI i).2 h), fun c => (h c).elim⟩
  obtain ⟨θ₀, a1, a2, a3, a4⟩ := WeilDeligneTheory.A.exists_crystalline_character_split (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity) (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) cm.tr hE
    (fun i : I => i.1) ψ (2 * hf m) (even_two_mul _) h_m h_d h_l h_ψ
  rw [eM] at a1 a2 a3 a4
  have hθ : IsHom (Gal M) θ₀ := hf.c1_hom a1
  have pol : ∀ s' ∈ Gal (kp M), s' ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * hf m) * (((θ₀ g : Ol l) : Ql l) * ((θ₀ (s' * g * s'⁻¹) : Ol l) : Ql l)) = 1 :=
    fun s' h1 h2' g hg => a2 s' h1 (fun c => h2' (by rw [← eM]; exact mem_Gal_sup.2 ⟨h1, c⟩)) g hg
  have odd : 2 * hf m = (m : ℤ) - 1 := by
    obtain ⟨k, hk⟩ := hm.odd_of_ne_two h2
    subst hk
    simp [hf]
  have ine : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∀ g ∈ Ine Q ⊓ Gal M,
      θ₀ g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-(a Q : ℤ)) := fun Q mQ lQ => by
    obtain ⟨i, x, hx, rfl⟩ := h_l Q mQ lQ
    have lR : (l : Zb) ∈ i.1 := (Same.symm ⟨x, hx, rfl⟩ : Same (kp M) (x • i.1) i.1).nat lQ
    have r0 : ∀ g ∈ Ine i.1 ⊓ Gal M, θ₀ g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-(a i.1 : ℤ)) := fun g hg => by
      have := a4 i g hg
      simpa only [ψ, if_pos lR] using this
    obtain ⟨A1, A2, -⟩ := ha i.1 (mI i) lR
    by_cases hxM : x ∈ Gal M
    · rw [A1 x hxM]
      exact hs.th1 hθ hxM r0
    · have e := A2 x hx hxM
      intro g hg
      rw [hs.th2 cm pol hx hxM r0 g hg]
      congr 1
      have : 1 ≤ m := hm.one_lt.le
      omega
  let wv : (Qb →+* Ql l) → ℤ := fun j => if h : ∃ Q : Ideal Zb, PadicHodge.Ind j Q then (a h.choose : ℤ) else 0
  have wv_eq : ∀ j Q, PadicHodge.Ind j Q → wv j = a Q := fun j Q h => by
    have ex : ∃ Q : Ideal Zb, PadicHodge.Ind j Q := ⟨Q, h⟩
    have e : ex.choose = Q := Ideal.ext fun x => (ex.choose_spec x).trans (h x).symm
    simp only [wv, dif_pos ex, e]
  refine ⟨M, σ, l, inferInstance, ι, θ₀, wv, st, σ1, σ2, a1, pol, fun Q mQ lQ =>
    ⟨fun g hg => hd Q mQ lQ (Subgroup.mem_inf.1 hg).1, a3 Q mQ lQ, ?_⟩, fun φ => ?_, fun P h => ?_⟩
  · have d := hs.deRham_of_eq_cyclotomic_zpow_on_inertia (k := M) ⟨fM, mQ, lQ⟩ (a3 Q mQ lQ).1.2.2.2 (a Q) (ine Q mQ lQ)
    exact ⟨d.1, fun j hj => by simp only [wv_eq j Q hj]; exact d.2 j hj⟩
  · obtain ⟨Q₀, mQ, lQ, iQ⟩ := (PadicHodge.trans l).ind (ι.symm.toRingHom.comp φ)
    have e : ∀ j, wv (ι.symm.toRingHom.comp (φ.comp (σ j : Qb →+* Qb))) = a ((σ j)⁻¹ • Q₀) := fun j =>
      wv_eq _ _ (hs.ind_conj iQ (σ j))
    simp only [e]
    rw [← hs.map_range_eq_progression (hm.odd_of_ne_two h2), ← (ha Q₀ mQ lQ).2.2, Multiset.map_map]
    rfl
  · have t := tc P h
    have r := hΨ2 P h θ₀ hθ fun g hg => by
      have := a4 ⟨P, Finset.mem_union_right _ h⟩ g hg
      simpa only [ψ, if_neg (lT P h)] using this
    exact ⟨t.1, (hM P h).1, lT P h, t.2.1, r.1, r.2.1, r.2.2⟩

end PolarisedDeformation
end
end
