import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.TwoCharacterSums
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.DeepCharacterCliffordTheory

theorem sel {α β ι : Type} [Fintype ι] (S : Multiset α) (f : α → Multiset β) (p : β → Prop) (Y : ι → Multiset β) (o : ι)
    (e : S.bind f = ∑ i, Y i) (h1 : ∀ y ∈ Y o, p y) (h2 : ∀ i, i ≠ o → ∀ y ∈ Y i, ¬ p y)
    (h3 : ∀ z, ∀ y ∈ f z, ∀ y' ∈ f z, p y → p y') : ∃ B B', S = B + B' ∧ B.bind f = Y o := by
  have a : ∀ S : Multiset α, (S.bind f).filter p = (S.filter fun z => ∀ y ∈ f z, p y).bind f := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons z S ih =>
      rw [Multiset.cons_bind, Multiset.filter_add, ih]
      by_cases c : ∀ y ∈ f z, p y
      · rw [Multiset.filter_cons_of_pos (p := fun z => ∀ y ∈ f z, p y) _ c, Multiset.cons_bind, Multiset.filter_eq_self.2 c]
      · rw [Multiset.filter_cons_of_neg (p := fun z => ∀ y ∈ f z, p y) _ c,
          Multiset.filter_eq_nil.2 fun y hy py => c fun y' hy' => h3 z y hy y' hy' py, zero_add]
  refine ⟨_, _, (Multiset.filter_add_not (fun z => ∀ y ∈ f z, p y) S).symm, ?_⟩
  rw [← a, e, ← Finset.add_sum_erase _ _ (Finset.mem_univ o), Multiset.filter_add, Multiset.filter_eq_self.2 h1,
    Multiset.filter_eq_nil.2, add_zero]
  intro y hy
  obtain ⟨i, hi, m⟩ := Multiset.mem_sum.1 hy
  exact h2 i (Finset.ne_of_mem_erase hi) y m
theorem exists_forall_of_forall_finset {ι κ : Type} (D : Set ι) (fD : D.Finite) (A : κ → Prop) (q : ι → κ → Prop) (P₀ : κ) (h₀ : A P₀)
    (h : ∀ T : Finset κ, T.Nonempty → (∀ P ∈ T, A P) → ∃ i ∈ D, ∀ P ∈ T, q i P) : ∃ i ∈ D, ∀ P, A P → q i P := by
  by_contra hn
  push Not at hn
  have : Nonempty κ := ⟨P₀⟩
  choose! Q hQ hQ' using hn
  obtain ⟨i, hi, e⟩ := h (insert P₀ (fD.toFinset.image Q)) ⟨P₀, by simp⟩ (fun P hP => by
    rcases Finset.mem_insert.1 hP with rfl | hP
    · exact h₀
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hP
      exact hQ i (fD.mem_toFinset.1 hi))
  exact hQ' i hi (e _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, fD.mem_toFinset.2 hi, rfl⟩)))
theorem clo (N₀ : Fld) (f : FiniteDimensional ℚ N₀) : ∃ N : Fld, FiniteDimensional ℚ N ∧ N₀ ≤ N ∧ ∀ F ≤ N, GalOver F N := by
  obtain ⟨N', fd, le, st, -⟩ := CMBaseChange.exists_normalClosure_rat N₀
  exact ⟨N', fd, le, fun F l => ⟨l, fun g _ h hh => mem_Gal.2 fun x hx => by
    have e := mem_Gal.1 hh (g⁻¹ x) (st _ x hx)
    show g (h (g⁻¹ x)) = x
    rw [e]; exact g.apply_symm_apply x⟩⟩
variable {k K M N N' : Fld} [NumberField k] [NumberField K] [NumberField M] {P : Ideal Zb} {Θ Θ' V V' : PrimeIndexedFunctionSystem} {m m' : ℕ}
  {χ ψ : Gal K →* ℂˣ} {a b g u : G}
theorem rp (S : IsCharacterSystem K m V) (hP : P.IsMaximal) : ∃ N₂ : Fld, FiniteDimensional ℚ N₂ ∧ ∀ N', K ≤ N' → N₂ ≤ N' →
    ∃ r : G → Mat m ℂ, DeepCharacterCliffordTheory.IsRepTrivialOn (WW K P) (InertiaOfLevel N' P) r ∧ ∀ g ∈ WW K P, V P g = (r g).trace := by
  obtain ⟨σ, ⟨N₂, f₂, sm⟩, hσ⟩ := S.1 P hP
  refine ⟨N₂, f₂, fun N' l l' => ?_⟩
  have ul : InertiaOfLevel N' P ≤ WW K P := u_le hP l
  exact ⟨subgroupExtendByZero₃ (H := WW K P) σ, ⟨(dif_pos (one_mem _)).trans (map_one σ), fun a ha b hb => by
      simp only [subgroupExtendByZero₃, dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb)]; exact map_mul σ ⟨a, ha⟩ ⟨b, hb⟩,
    fun v hv => (dif_pos (ul hv)).trans (sm _ ⟨hv.1, Gal_anti l hv.2⟩ (Gal_anti l' hv.2)), ul⟩, fun g hg => by
      refine (congrFun hσ g).trans ((dif_pos hg).trans ?_)
      simp only [subgroupExtendByZero₃, dif_pos hg]⟩
theorem loc (S : IsCharacterSystem K m V) (S' : IsCharacterSystem K m' V') (hP : P.IsMaximal) (fN : FiniteDimensional ℚ N) (l : K ≤ N) {ι : Type} [Fintype ι]
    (d : ι → G → ℂ) (μ : ι → G → ℂ) (hμ : ∀ i, IsMultiplicativeOn₂ (InertiaOfLevel N P) (μ i)) (D : G → ℂ)
    (hD : ∀ g ∈ WW K P, (∑ i, if ∀ u ∈ InertiaOfLevel N P, μ i u = 1 then d i g else 0) = D g)
    (h : ∀ g ∈ WW K P, ∀ u ∈ InertiaOfLevel N P, V P (g * u) + V' P (g * u) = ∑ i, d i g * μ i u) (h1 : ∀ u ∈ InertiaOfLevel N P, V P u = D 1)
    (hg : g ∈ WW K P) : V P g = D g := by
  obtain ⟨N₁, f₁, k₁⟩ := rp S hP
  obtain ⟨N₂, f₂, k₂⟩ := rp S' hP
  let N' : Fld := N ⊔ (N₁ ⊔ N₂)
  have fN' : FiniteDimensional ℚ N' := inferInstance
  obtain ⟨r, R, t⟩ := k₁ N' (l.trans le_sup_left) (le_sup_left.trans le_sup_right)
  obtain ⟨r', R', t'⟩ := k₂ N' (l.trans le_sup_left) (le_sup_right.trans le_sup_right)
  have := fiU (P := P) fN' (InertiaOfLevel N P) inf_le_left
  have ul : InertiaOfLevel N P ≤ WW K P := u_le hP l
  have uu : InertiaOfLevel N' P ≤ InertiaOfLevel N P := inf_le_inf_left _ (Gal_anti le_sup_left)
  have nz : ((InertiaOfLevel N' P).relIndex (InertiaOfLevel N P) : ℂ) ≠ 0 := idx_ne
  have tr : ∀ {n : ℕ} {W : PrimeIndexedFunctionSystem} {r : G → Mat n ℂ}, DeepCharacterCliffordTheory.IsRepTrivialOn (WW K P) (InertiaOfLevel N' P) r → (∀ g ∈ WW K P, W P g = (r g).trace) → ∀ g ∈ WW K P,
      (r g * pj (InertiaOfLevel N P) (InertiaOfLevel N' P) r).trace = ((InertiaOfLevel N' P).relIndex (InertiaOfLevel N P) : ℂ)⁻¹ * CosetSum₂ (InertiaOfLevel N P) (InertiaOfLevel N' P) fun u => W P (g * u) :=
    fun R t g hg => by
      rw [mul_cosetProjector, trace_cosetProjector]; congr 1
      exact cosetSum_congr fun u hu => by rw [t _ (mul_mem hg (ul hu)), R.mul _ hg _ (ul hu)]
  have sm : ∀ g ∈ WW K P, (r g * pj (InertiaOfLevel N P) (InertiaOfLevel N' P) r).trace + (r' g * pj (InertiaOfLevel N P) (InertiaOfLevel N' P) r').trace = D g := fun g hg => by
    have e := cosetSum_character_combination (U := InertiaOfLevel N P) (U' := InertiaOfLevel N' P) (fun i => d i g) μ hμ (fun u => V P (g * u) + V' P (g * u)) (h g hg) fun u hu v hv => by
      have w := mul_mem hg (ul hu)
      simp only [← mul_assoc]
      rw [t _ w, t' _ w, t _ (mul_mem w (R.le hv)), t' _ (mul_mem w (R.le hv)), R.inv w hv, R'.inv w hv]
    rw [hD g hg] at e
    rw [tr R t g hg, tr R' t' g hg, ← mul_add, inv_mul_eq_iff_eq_mul₀ nz, ← e]
    have := Fintype.ofFinite (InertiaOfLevel N P ⧸ (InertiaOfLevel N' P).subgroupOf (InertiaOfLevel N P))
    simp only [CosetSum₂, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  have e1 : (pj (InertiaOfLevel N P) (InertiaOfLevel N' P) r).trace = D 1 := by
    have := tr R t 1 (one_mem _)
    rw [R.one, one_mul, cosetSum_congr (f' := fun _ => D 1) fun u hu => by rw [one_mul, h1 u hu], cosetSum_const₂, nsmul_eq_mul,
      inv_mul_cancel_left₀ nz] at this
    exact this
  have z' : pj (InertiaOfLevel N P) (InertiaOfLevel N' P) r' = 0 := idem_zero _ (R'.res ul uu).idem (by
    have := sm 1 (one_mem _)
    rw [R.one, R'.one, one_mul, one_mul, e1] at this
    simpa using this)
  have z : 1 - pj (InertiaOfLevel N P) (InertiaOfLevel N' P) r = 0 := idem_zero _ (by simp [mul_sub, sub_mul, (R.res ul uu).idem]) (by
    rw [Matrix.trace_sub, e1, ← h1 1 (one_mem _), t 1 (one_mem _), R.one, sub_self])
  have := sm g hg
  rwa [z', ← sub_eq_zero.1 z, mul_one, mul_zero, Matrix.trace_zero, add_zero, ← t g hg] at this
end SolubleTowers.TwoCharacterSums
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.TwoCharacterSums
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.DeepCharacterCliffordTheory
variable {F k K M N N' : Fld} [NumberField F] [NumberField k] [NumberField K] [NumberField M] {P : Ideal Zb} {Θ Θ' V V' : PrimeIndexedFunctionSystem} {m m' : ℕ}
  {χ ψ : Gal K →* ℂˣ} {a b g u : G}

def AuxiliaryFormSystem (k : Fld) (Θ Θ' : PrimeIndexedFunctionSystem) (χ ψ : Gal K →* ℂˣ) : PrimeIndexedFunctionSystem :=
  CharacterSystemRestriction K (IndS k K (Θ * cS K (χ * ψ)) * IndS k K (Θ' * cS K ψ⁻¹)) * cS K χ⁻¹
def mu (χ ψ : Gal K →* ℂˣ) (a b u : G) : ℂ := DeepCharacterCliffordTheory.lam (χ * ψ) a u * DeepCharacterCliffordTheory.lam ψ⁻¹ b u * p0 χ⁻¹ u
def dd (Θ Θ' : PrimeIndexedFunctionSystem) (χ ψ : Gal K →* ℂˣ) (P : Ideal Zb) (a b g : G) : ℂ :=
  tm (Θ * cS K (χ * ψ)) P g a * tm (Θ' * cS K ψ⁻¹) P g b * cS K χ⁻¹ P g
abbrev Q (k K : Fld) := Gal k ⧸ (Gal K).subgroupOf (Gal k)
def oo (k K : Fld) : Q k K := QuotientGroup.mk 1
theorem out_iff (i : Q k K) : (i.out : G) ∈ Gal K ↔ i = oo k K := by
  rw [oo, ← QuotientGroup.out_eq' i, eq_comm, QuotientGroup.eq, QuotientGroup.out_eq']
  simp [Subgroup.mem_subgroupOf]
theorem res_of {H : Subgroup G} {θ : G → ℂ} (hg : g ∈ H) : restrictConjCharacter H 1 θ g = θ g := by simp [restrictConjCharacter, subgroupExtendByZero₃, hg]
theorem res_not {H : Subgroup G} {θ : G → ℂ} (hg : g ∉ H) : restrictConjCharacter H 1 θ g = 0 := by simp [restrictConjCharacter, subgroupExtendByZero₃, hg]
theorem p0_mul (g : G) : p0 (χ * ψ) g = p0 χ g * p0 ψ g := by simp only [subgroupExtendByZero₃]; split_ifs <;> simp
theorem lam_K (ha : a ∈ Gal K) (hg : g ∈ Gal K) : DeepCharacterCliffordTheory.lam ψ a g = p0 ψ g := by
  simpa [DeepCharacterCliffordTheory.lam] using (p0_mu (ψ := ψ)).cls (inv_mem ha) hg
theorem mu_o (ha : a ∈ Gal K) (hb : b ∈ Gal K) (hg : g ∈ Gal K) : mu χ ψ a b g = 1 := by
  have a1 := (p0_mu (ψ := ψ)).ne hg
  have a2 := (p0_mu (ψ := χ)).ne hg
  rw [mu, lam_K ha hg, lam_K hb hg, p0_mul, p0_inv, p0_inv]; field_simp
theorem cjM (gl : GalOver k M) (ha : a ∈ Gal k) (hg : g ∈ Gal M) : a⁻¹ * g * a ∈ Gal M := by
  simpa using gl.2 _ (inv_mem ha) _ hg
theorem lam_M (gl : GalOver k N) (l : K ≤ N) (ha : a ∈ Gal k) : IsMultiplicativeOn₂ (Gal N) (DeepCharacterCliffordTheory.lam ψ a) := ⟨by simp [DeepCharacterCliffordTheory.lam, p0_mu.1], fun x hx y hy => by
  rw [DeepCharacterCliffordTheory.lam, DeepCharacterCliffordTheory.lam, DeepCharacterCliffordTheory.lam, ← p0_mu.2 _ (Gal_anti l (gl.2 _ (inv_mem ha) _ hx |> fun h => by simpa using h))
    _ (Gal_anti l (gl.2 _ (inv_mem ha) _ hy |> fun h => by simpa using h))]
  congr 1; group⟩
theorem mu_M (gl : GalOver k N) (l : K ≤ N) (ha : a ∈ Gal k) (hb : b ∈ Gal k) : IsMultiplicativeOn₂ (Gal N) (mu χ ψ a b) :=
  ((lam_M gl l ha).mul (lam_M gl l hb)).mul ⟨p0_mu.1, fun x hx y hy => p0_mu.2 x (Gal_anti l hx) y (Gal_anti l hy)⟩
theorem mu_U (gl : GalOver k N) (l : K ≤ N) (ha : a ∈ Gal k) (hb : b ∈ Gal k) : IsMultiplicativeOn₂ (InertiaOfLevel N P) (mu χ ψ a b) :=
  ⟨(mu_M gl l ha hb).1, fun x hx y hy => (mu_M gl l ha hb).2 x hx.2 y hy.2⟩
theorem lam_lev (gl : GalOver k N) (l : K ≤ N) (ha : a ∈ Gal k) (t : ∀ g : Gal K, (g : G) ∈ Gal N → χ g = 1) (hu : u ∈ Gal N) :
    DeepCharacterCliffordTheory.lam χ a u = 1 := by
  have h : a⁻¹ * u * a ∈ Gal N := by simpa using gl.2 _ (inv_mem ha) _ hu
  rw [DeepCharacterCliffordTheory.lam, p0, subgroupExtendByZero₃, dif_pos (Gal_anti l h), t _ h]; rfl
structure DeepDataAt (k N : Fld) (χ ψ : Gal K →* ℂˣ) (P : Ideal Zb) : Prop where
  L : Lvl k K N
  D : Deep k N χ P
  ex : ∃ N', Lvl k K N' ∧ N ≤ N' ∧ (∀ g : Gal K, (g : G) ∈ Gal N' → χ g = 1) ∧ Deep k N' ψ P
theorem triv_iff (d : DeepDataAt k N χ ψ P) (ha : a ∈ Gal k) (hb : b ∈ Gal k) :
    (∀ u ∈ InertiaOfLevel N P, mu χ ψ a b u = 1) ↔ a ∈ Gal K ∧ b ∈ Gal K := by
  refine ⟨fun h => ?_, fun h u hu => mu_o h.1 h.2 (Gal_anti d.L.2.2 hu.2)⟩
  obtain ⟨N', L', le, t, D'⟩ := d.ex
  have e : ∀ u, mu χ ψ a b u = (DeepCharacterCliffordTheory.lam χ a u * (DeepCharacterCliffordTheory.lam χ 1 u)⁻¹) * (DeepCharacterCliffordTheory.lam ψ a u * (DeepCharacterCliffordTheory.lam ψ b u)⁻¹) := fun u => by
    simp only [mu, DeepCharacterCliffordTheory.lam, p0_mul, p0_inv, inv_one, one_mul, mul_one]; ring
  have ab : a⁻¹ * b ∈ Gal K := (deep_iff L' D' ha hb).1 fun u hu => by
    have := h u ⟨hu.1, Gal_anti le hu.2⟩
    rwa [e, lam_lev L'.2.1 L'.2.2 ha t hu.2, lam_lev L'.2.1 L'.2.2 (one_mem _) t hu.2, inv_one, one_mul, one_mul] at this
  have a1 : a⁻¹ * 1 ∈ Gal K := (deep_iff d.L d.D ha (one_mem _)).1 fun u hu => by
    have := h u hu
    rwa [e, (deep_iff d.L (ψ := ψ) (P := P) (t := a) (t' := b) (fun t ht t' ht' c => by
      obtain ⟨u, hu, x⟩ := D' t ht t' ht' c
      exact ⟨u, ⟨hu.1, Gal_anti le hu.2⟩, x⟩) ha hb).2 ab u hu, mul_one] at this
  have aK : a ∈ Gal K := by simpa using a1
  exact ⟨aK, by simpa using mul_mem aK ab⟩
theorem triv_o (d : DeepDataAt k N χ ψ P) (i : Q k K × Q k K) :
    (∀ u ∈ InertiaOfLevel N P, mu χ ψ i.1.out i.2.out u = 1) ↔ i = (oo k K, oo k K) := by
  rw [triv_iff d i.1.out.2 i.2.out.2, out_iff, out_iff, Prod.ext_iff]
theorem f1 [Fintype (Q k K)] (L : Lvl k K N) (hP : P.IsMaximal) (l : LevAt k N Θ P) (l' : LevAt k N Θ' P) (hg : g ∈ WW K P)
    (hu : u ∈ InertiaOfLevel N P) : AuxiliaryFormSystem k Θ Θ' χ ψ P (g * u) =
      ∑ i : Q k K × Q k K, dd Θ Θ' χ ψ P i.1.out i.2.out g * mu χ ψ i.1.out i.2.out u := by
  have w := u_le hP L.2.2 hu
  simp only [AuxiliaryFormSystem, Pi.mul_apply, CharacterSystemRestriction, res_of (mul_mem hg w)]
  rw [ind_u L hP l le_rfl hu, ind_u L hP l' le_rfl hu, cS_mul hP w, Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, dd, mu]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem tm_eq_of_mem_gal (e : Eqv (Gal K) Θ) (ha : a ∈ Gal K) : tm Θ P g a = Θ P g := by
  rw [e.tm (t' := 1) (by simpa using ha)]; simp [tm]
theorem f3 [Fintype (Q k K)] (d : DeepDataAt k N χ ψ P) (hP : P.IsMaximal) (e : Eqv (Gal K) Θ) (e' : Eqv (Gal K) Θ') (hg : g ∈ WW K P) :
    (∑ i : Q k K × Q k K, if ∀ u ∈ InertiaOfLevel N P, mu χ ψ i.1.out i.2.out u = 1 then dd Θ Θ' χ ψ P i.1.out i.2.out g else 0) =
      Θ P g * Θ' P g := by
  simp only [triv_o d, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have o := (out_iff (oo k K)).2 rfl
  have gK := (w_le hP hg).2
  have := mu_o (χ := χ) (ψ := ψ) o o gK
  rw [mu, lam_K o gK, lam_K o gK] at this
  rw [dd, tm_eq_of_mem_gal (e.mul cS_eqv) o, tm_eq_of_mem_gal (e'.mul cS_eqv) o]
  simp only [Pi.mul_apply, cS_of hP hg]
  linear_combination Θ P g * Θ' P g * this
theorem inv_conj_mem_weilGroup₂ (gl : GalOver k M) (hP : P.IsMaximal) (ha : a ∈ Gal k) (hg : g ∈ WW M P) : a⁻¹ * g * a ∈ WW M (a⁻¹ • P) := by
  rw [w_sub hP gl.1] at hg
  rw [w_sub (mx hP _) gl.1]
  exact ⟨(mem_weilGroup_smul_iff hP (inv_mem ha)).2 (by simpa [mul_assoc] using hg.1), cjM gl ha hg.2⟩
theorem wMK (l : K ≤ M) (hP : P.IsMaximal) (hg : g ∈ WW M P) : g ∈ WW K P := by
  rw [w_sub hP l] at hg; exact hg.1
theorem fM [Fintype (Q k K)] (gl : GalOver k M) (l : K ≤ M) (hP : P.IsMaximal) (hg : g ∈ WW M P) : AuxiliaryFormSystem k Θ Θ' χ ψ P g =
    ∑ i : Q k K × Q k K, tm Θ P g i.1.out * tm Θ' P g i.2.out * mu χ ψ i.1.out i.2.out g := by
  have w := wMK l hP hg
  have c : ∀ (Θ : PrimeIndexedFunctionSystem) (ψ : Gal K →* ℂˣ) (i : Q k K), tm (Θ * cS K ψ) P g i.out = tm Θ P g i.out * DeepCharacterCliffordTheory.lam ψ i.out g := fun Θ ψ i => by
    simp only [tm, Pi.mul_apply, DeepCharacterCliffordTheory.lam, cS_of (mx hP _) (wMK l (mx hP _) (inv_conj_mem_weilGroup₂ gl hP i.out.2 hg))]
  simp only [AuxiliaryFormSystem, Pi.mul_apply, CharacterSystemRestriction, res_of w]
  rw [ind_sum, ind_sum, cS_of hP w, Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, c, mu]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem muM (gl : GalOver k M) (l : K ≤ M) (fχ : HasFiniteLevel₅ χ) (fψ : HasFiniteLevel₅ ψ) (ha : a ∈ Gal k) (hb : b ∈ Gal k) :
    ∃ ν : Gal M →* ℂˣ, HasFiniteLevel₅ ν ∧ ∀ g ∈ Gal M, p0 ν g = mu χ ψ a b g := by
  obtain ⟨N₁, f₁, t₁⟩ := fχ
  obtain ⟨N₂, f₂, t₂⟩ := fψ
  obtain ⟨N, f, le, gN⟩ := clo (M ⊔ (N₁ ⊔ N₂)) inferInstance
  have lM : M ≤ N := le_sup_left.trans le
  have g' := gN k (gl.1.trans lM)
  have s₁ : ∀ g : Gal K, (g : G) ∈ Gal N → χ g = 1 := fun g hg => t₁ g (Gal_anti ((le_sup_left.trans le_sup_right).trans le) hg)
  have s₂ : ∀ g : Gal K, (g : G) ∈ Gal N → ψ g = 1 := fun g hg => t₂ g (Gal_anti ((le_sup_right.trans le_sup_right).trans le) hg)
  refine ⟨(mu_M (χ := χ) (ψ := ψ) gl l ha hb).hom.toHomUnits, ⟨N, f, fun g hg => Units.ext ?_⟩, fun g hg => dif_pos hg⟩
  show mu χ ψ a b g = 1
  have z := lam_lev (χ := χ⁻¹) g' (l.trans lM) (one_mem _) (fun g hg => by simp [s₁ g hg]) hg
  simp only [DeepCharacterCliffordTheory.lam, inv_one, one_mul, mul_one] at z
  rw [mu, lam_lev g' (l.trans lM) ha (fun g hg => by simp [s₁ g hg, s₂ g hg]) hg,
    lam_lev g' (l.trans lM) hb (fun g hg => by simp [s₂ g hg]) hg, z]; simp
end SolubleTowers.TwoCharacterSums
end
end
