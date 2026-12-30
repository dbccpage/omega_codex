import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
open NumberField
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.DeepCharacterCliffordTheory
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement SolubleTowers.N
variable {F K N N' : Fld} {ψ : Gal K →* ℂˣ} {P Q : Ideal Zb} {s t g u : G} {Θ V : PrimeIndexedFunctionSystem} {n : ℕ} {l l' : G → ℂ}
def DeepCharacterClifford (F N' : Fld) (n : ℕ) (V : PrimeIndexedFunctionSystem) (Q : Ideal Zb) : Prop := Q.IsMaximal ∧ ∃ r : G → Mat n ℂ, IsRepTrivialOn (WW F Q) (InertiaOfLevel N' Q) r ∧
  ∀ g ∈ WW F Q, V Q g = (r g).trace
def IsotypicAverage₂ (N N' : Fld) (V : PrimeIndexedFunctionSystem) (Q : Ideal Zb) (l : G → ℂ) (g : G) : ℂ :=
  ((InertiaOfLevel N' Q).relIndex (InertiaOfLevel N Q) : ℂ)⁻¹ * CosetSum₂ (InertiaOfLevel N Q) (InertiaOfLevel N' Q) fun u => V Q (g * u) * (l u)⁻¹
def Th (N N' : Fld) (V : PrimeIndexedFunctionSystem) (ψ : Gal K →* ℂˣ) : PrimeIndexedFunctionSystem := fun Q g => cS K ψ⁻¹ Q g * IsotypicAverage₂ N N' V Q (p0 ψ) g
theorem Deep.cj (G : GalOver F N) (D : Deep F N ψ P) (hs : s ∈ Gal F) : Deep F N ψ (s • P) := fun t ht t' ht' c => by
  obtain ⟨u, hu, d⟩ := D _ (mul_mem (inv_mem hs) ht) _ (mul_mem (inv_mem hs) ht') (by simpa [mul_assoc] using c)
  exact ⟨_, (mem_inertiaOfLevel_iff_conj_mem G hs u).1 hu, by simpa [mul_assoc] using d⟩
theorem LevAt.cj (D : LevAt F N Θ P) (hs : s ∈ Gal F) : LevAt F N Θ (s • P) := fun t ht => by
  simpa only [mul_smul] using D _ (mul_mem ht hs)
variable [NumberField F] [NumberField K]
theorem DeepCharacterClifford.cj (G : GalOver F N') (e : Eqv (Gal F) V) (h : DeepCharacterClifford F N' n V P) (hs : s ∈ Gal F) : DeepCharacterClifford F N' n V (s • P) := by
  obtain ⟨hP, r, R, k⟩ := h
  refine ⟨mx hP s, fun g => r (s⁻¹ * g * s), ⟨by simp [R.one], fun a ha b hb => ?_, fun v hv => R.lev _ ?_, u_le (mx hP s) G.1⟩,
    fun g hg => ?_⟩
  · rw [← R.mul _ ((mem_weilGroup_smul_iff hP hs).1 ha) _ ((mem_weilGroup_smul_iff hP hs).1 hb)]; congr 1; group
  · exact (mem_inertiaOfLevel_iff_conj_mem G hs _).2 (by simpa [mul_assoc] using hv)
  · rw [← k _ ((mem_weilGroup_smul_iff hP hs).1 hg), ← e s hs P]; congr 1; group
theorem DeepCharacterClifford.inv (S : IsCharacterSystem F n V) (h : DeepCharacterClifford F N' n V P) {v : G} (hv : v ∈ InertiaOfLevel N' P) : V P (g * v) = V P g := by
  obtain ⟨hP, r, R, k⟩ := h
  by_cases hg : g ∈ WW F P
  · rw [k _ hg, k _ (mul_mem hg (R.le hv)), R.inv hg hv]
  · rw [characterSystem_eq_zero_of_notMem S hP hg, characterSystem_eq_zero_of_notMem S hP (by rwa [mul_mem_cancel_right (R.le hv)])]
theorem nm {W : Subgroup G} (G : GalOver F N) (G' : GalOver F N') (le : InertiaOfLevel N P ≤ W) (w : W ≤ Dec P ⊓ Gal F) : NormalisesSubgroupPair W (InertiaOfLevel N P) (InertiaOfLevel N' P) :=
  ⟨le, fun s hs => by
    have e : s • P = P := (w hs).1
    exact ⟨fun a => by simpa only [e] using mem_inertiaOfLevel_iff_conj_mem (P := P) G (w hs).2 a, fun a => by simpa only [e] using mem_inertiaOfLevel_iff_conj_mem (P := P) G' (w hs).2 a⟩⟩
structure Lev (F N N' : Fld) {K : Fld} (ψ : Gal K →* ℂˣ) : Prop where
  L : Lvl F K N
  gl : GalOver F N'
  fd : FiniteDimensional ℚ N'
  le : N ≤ N'
  tr : ∀ g : Gal K, (g : G) ∈ Gal N' → ψ g = 1
variable (Λ : Lev F N N' ψ) (S : IsCharacterSystem F n V)
include Λ
theorem Lev.uu : InertiaOfLevel N' P ≤ InertiaOfLevel N P := inf_le_inf_left _ (Gal_anti Λ.le)
theorem Lev.lv (ht : t ∈ Gal F) : IsCharacterTrivialOn (InertiaOfLevel N P) (InertiaOfLevel N' P) (lam ψ t) := ⟨lam_mu Λ.L ht, fun v hv => by
  have k := (u_cj' Λ.gl ht hv).2
  rw [lam, p0, subgroupExtendByZero₃, dif_pos (Gal_anti (Λ.L.2.2.trans Λ.le) k), Λ.tr _ k]; rfl⟩
theorem Lev.lv0 : IsCharacterTrivialOn (InertiaOfLevel N P) (InertiaOfLevel N' P) (p0 ψ) := by
  simpa only [show lam ψ 1 = p0 ψ from funext fun u => by simp [lam]] using Λ.lv (P := P) (one_mem _)
include S
theorem twisted_value_invariant_inertiaOfLevel (h : DeepCharacterClifford F N' n V P) (k : IsCharacterTrivialOn (InertiaOfLevel N P) (InertiaOfLevel N' P) l) : ∀ u ∈ InertiaOfLevel N P, ∀ v ∈ InertiaOfLevel N' P,
    V P (g * (u * v)) * (l (u * v))⁻¹ = V P (g * u) * (l u)⁻¹ := fun u hu v hv => by
  rw [← mul_assoc, h.inv S hv, k.1.2 u hu v (Λ.uu hv), k.2 v hv, mul_one]
theorem EE_conj_eq (h : DeepCharacterClifford F N' n V P) (hs : s ∈ Gal F) (k : IsCharacterTrivialOn (InertiaOfLevel N (s • P)) (InertiaOfLevel N' (s • P)) l') (e : ∀ u ∈ InertiaOfLevel N P, l' (s * u * s⁻¹) = l u) :
    IsotypicAverage₂ N N' V (s • P) l' (s * g * s⁻¹) = IsotypicAverage₂ N N' V P l g := by
  have := fiU (P := P) Λ.fd (InertiaOfLevel N P) inf_le_left
  have := fiU (P := s • P) Λ.fd (InertiaOfLevel N (s • P)) inf_le_left
  have c := cosetSum_conj (f := fun _ => (1 : ℂ)) (fun _ _ _ _ => rfl) s (mem_inertiaOfLevel_iff_conj_mem (P := P) Λ.L.2.1 hs) (mem_inertiaOfLevel_iff_conj_mem (P := P) Λ.gl hs)
  simp only [cosetSum_const₂, nsmul_one] at c
  rw [IsotypicAverage₂, IsotypicAverage₂, c, ← cosetSum_conj (twisted_value_invariant_inertiaOfLevel Λ S (h.cj Λ.gl S.2.2 hs) k) s (mem_inertiaOfLevel_iff_conj_mem Λ.L.2.1 hs) (mem_inertiaOfLevel_iff_conj_mem Λ.gl hs)]
  congr 1
  refine cosetSum_congr fun u hu => ?_
  rw [e u hu, ← S.2.2 s hs P (g * u)]
  congr 2; group
theorem isotypicSystem_conj (h : DeepCharacterClifford F N' n V P) (hF : F ≤ K) (hs : s ∈ Gal K) : Th N N' V ψ (s • P) (s * g * s⁻¹) = Th N N' V ψ P g := by
  rw [Th, Th, cS_eqv s hs, EE_conj_eq Λ S h (Gal_anti hF hs) Λ.lv0 fun u hu => p0_mu.cls hs (Gal_anti Λ.L.2.2 hu.2)]
theorem Th_rep (h : DeepCharacterClifford F N' n V P) (hF : F ≤ K) : ∃ (d : ℕ) (ρ : WW K P →* Mat d ℂ), (∀ u : WW K P, (u : G) ∈ InertiaOfLevel N P → ρ u = 1) ∧
    Th N N' V ψ P = ch ρ := by
  obtain ⟨hP, r, R, k⟩ := h
  have := fiU (P := P) Λ.fd (InertiaOfLevel N P) inf_le_left
  have wl : WW K P ≤ WW F P := by rw [w_sub hP hF]; exact inf_le_left
  have ul := u_le hP Λ.L.2.2
  have R' : IsRepTrivialOn (WW K P) (InertiaOfLevel N' P) r := R.res wl (Λ.uu.trans ul)
  obtain ⟨d, ρ, a, b⟩ := inv_rep (nm Λ.L.2.1 Λ.gl ul (wl.trans (w_le hP))) Λ.uu (R'.tw (l := p0 ψ)
    ⟨⟨p0_mu.1, fun a ha b hb => p0_mu.2 a (w_le hP ha).2 b (w_le hP hb).2⟩, Λ.lv0.2⟩)
  refine ⟨d, ρ, a, funext fun g => ?_⟩
  by_cases hg : g ∈ WW K P
  · rw [ch, subgroupExtendByZero₃, dif_pos hg, b, Th, IsotypicAverage₂, cS_of hP hg, p0_inv, mul_left_comm, ← cosetSum_const_mul₂]
    congr 1
    refine cosetSum_congr fun u hu => ?_
    rw [k _ (wl (mul_mem hg (ul hu))), Matrix.trace_smul, p0_mu.2 _ (w_le hP hg).2 _ (w_le hP (ul hu)).2, smul_eq_mul]; ring
  · rw [ch, subgroupExtendByZero₃, dif_neg hg, Th, cS_not hg, zero_mul]
variable {F₁ : Fld} [NumberField F₁] [NumberField (K ⊔ F₁ : Fld)] {m : ℕ} (G₁ : GalOver F F₁) (S₁ : IsCharacterSystem (K ⊔ F₁) m Θ) (hN : F₁ ≤ N)
  (e : CharacterSystemRestriction F₁ V = IndS F₁ (K ⊔ F₁) (Θ * cS K ψ))
include G₁ S₁ hN e
theorem V_u [Fintype (Gal F₁ ⧸ (Gal (K ⊔ F₁)).subgroupOf (Gal F₁))] (hP : P.IsMaximal) (l : LevAt F N Θ P) (hg : g ∈ WW F₁ P)
    (hu : u ∈ InertiaOfLevel N P) : V P (g * u) = ∑ i : Gal F₁ ⧸ (Gal (K ⊔ F₁)).subgroupOf (Gal F₁), tm (Θ * cS K ψ) P g i.out * lam ψ i.out u := by
  rw [← ind_u Λ.L hP l G₁.1 hu, ← e]
  simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, mul_mem hg (u_le hP hN hu)]
theorem Th_res (h : DeepCharacterClifford F N' n V P) (D : Deep F N ψ P) (l : LevAt F N Θ P) : restrictConjCharacter (WW (K ⊔ F₁) P) 1 (Th N N' V ψ P) = Θ P := by
  have hP := h.1
  have := fiU (P := P) Λ.fd (InertiaOfLevel N P) inf_le_left
  let _ := ft F₁ (K ⊔ F₁)
  funext g
  by_cases hg : g ∈ WW (K ⊔ F₁) P
  swap
  · rw [characterSystem_eq_zero_of_notMem S₁ hP hg]; exact dif_neg hg
  have g1 : g ∈ WW F₁ P := ((w_sub hP le_sup_right).le hg).1
  have g2 : g ∈ WW K P := ((w_sub hP le_sup_left).le hg).1
  have l1 : ∀ u, p0 ψ u = lam ψ 1 u := fun u => by simp [lam]
  rw [restrictConjCharacter, subgroupExtendByZero₃, dif_pos hg]
  simp only [inv_one, one_mul, mul_one, Th, IsotypicAverage₂]
  rw [cosetSum_character_combination (ι := Gal F₁ ⧸ (Gal (K ⊔ F₁)).subgroupOf (Gal F₁)) (fun i => tm (Θ * cS K ψ) P g i.out)
    (fun i u => lam ψ i.out u * (lam ψ 1 u)⁻¹) (fun i => (lam_mu Λ.L (Gal_anti G₁.1 i.out.2)).mul (lam_mu Λ.L (one_mem _)).inv) _
    (fun u hu => by simp only [V_u Λ S G₁ S₁ hN e hP l g1 hu, l1, Finset.sum_mul, mul_assoc]) (twisted_value_invariant_inertiaOfLevel Λ S h Λ.lv0),
    ← mul_assoc _⁻¹, inv_mul_cancel₀ idx_ne, one_mul]
  simp only [deep_iff Λ.L D (Gal_anti G₁.1 (Subtype.prop _)) (one_mem _)]
  rw [pick (tm (Θ * cS K ψ) P g) (fun a ha => by simp [mem_Gal_sup, ha]) (one_mem _) fun a k =>
    (Eqv.mul S₁.2.2 fun s hs => cS_eqv s (Gal_sup_le_left hs)).tm k]
  simp only [tm, inv_one, one_smul, one_mul, mul_one, Pi.mul_apply]
  rw [mul_left_comm, mul_comm (cS K ψ⁻¹ P g), cS_cc hP g2, mul_one]
theorem Th_ind (hF : F ≤ K) (sj : ∀ g ∈ Gal F, ∃ a ∈ Gal K, a⁻¹ * g ∈ Gal F₁) (h : DeepCharacterClifford F N' n V P) (D : Deep F N ψ P) (l : LevAt F N Θ P) :
    IndS F K (Th N N' V ψ * cS K ψ) P = V P := by
  have hP := h.1
  have := fiU (P := P) Λ.fd (InertiaOfLevel N P) inf_le_left
  let _ := ft F₁ (K ⊔ F₁)
  let _ := ft F K
  funext g
  have wi : ∀ t ∈ Gal F, t⁻¹ * g * t ∈ WW K (t⁻¹ • P) ↔ g ∈ WW F P ∧ t⁻¹ * g * t ∈ Gal K := fun t ht => by
    rw [w_sub (mx hP _) hF, Subgroup.mem_inf, mem_weilGroup_smul_iff hP (inv_mem ht)]; simp [mul_assoc]
  rw [ind_sum]
  by_cases hg : g ∈ WW F P
  swap
  · rw [characterSystem_eq_zero_of_notMem S hP hg]
    exact Finset.sum_eq_zero fun i _ => by rw [tm, Pi.mul_apply, Pi.mul_apply, cS_not fun c => hg ((wi _ i.out.2).1 c).1, mul_zero]
  obtain ⟨-, r, R, k⟩ := id h
  have ul : InertiaOfLevel N P ≤ WW F P := u_le hP Λ.L.2.1.1
  have nn := nm Λ.L.2.1 Λ.gl ul (w_le hP)
  have E := sum_eigenProjector_eq_one nn Λ.uu R (ι := Gal F ⧸ (Gal K).subgroupOf (Gal F)) (fun i => lam ψ i.out) (fun i => Λ.lv i.out.2)
    (fun i j c => D _ i.out.2 _ j.out.2 fun a => c (by
      rw [← i.out_eq, ← j.out_eq]; exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 a))) m fun u hu => by
      have a := cosetSum_map (U := Gal F₁) (U' := Gal (K ⊔ F₁)) (V := Gal F) (V' := Gal K) id (fun t => m * lam ψ t u)
        (fun a ha => Gal_anti G₁.1 ha) (fun a ha b hb => by simp [mem_Gal_sup, mul_mem (inv_mem ha) hb])
        (fun c hc => by
          obtain ⟨a, ha, b⟩ := sj _ (inv_mem hc)
          exact ⟨_, inv_mem b, by simpa using inv_mem ha⟩)
        fun c hc c' _ j => by rw [lam_eq Λ.L hc j hu]
      simp only [CosetSum₂, finsum_eq_sum_of_fintype, id] at a
      rw [← a, ← k _ (ul hu), ← one_mul u, V_u Λ S G₁ S₁ hN e hP l (one_mem _) hu, one_mul u]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [tm, characterSystem_apply_one S₁ (mx hP _), cS_of (mx hP _) (one_mem _), p0_mu.1]
  rw [k g hg, ← mul_one (r g), ← E, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht := i.out.2
  generalize (i.out : G) = t at ht
  rw [tm, Pi.mul_apply, Pi.mul_apply]
  by_cases c : t⁻¹ * g * t ∈ Gal K
  · have := EE_conj_eq (g := g) (l := lam ψ t) Λ S h (inv_mem ht) Λ.lv0 fun u _ => by rw [inv_inv, lam]
    rw [inv_inv] at this
    rw [Th, this, mul_right_comm, mul_comm (cS K ψ⁻¹ _ _), cS_cc (mx hP _) ((wi t ht).2 ⟨hg, c⟩), one_mul, trace_mul_eigenProjector R ul hg, IsotypicAverage₂]
    congr 1
    exact cosetSum_congr fun u hu => by rw [k _ (mul_mem hg (ul hu))]
  · have gt := mul_mem (w_le hP hg).2 ht
    rw [cS_not fun a => c ((wi t ht).1 a).2, mul_zero, tr_off nn Λ.uu R (Λ.lv ht) (Λ.lv gt) (D _ ht _ gt (by rwa [← mul_assoc])) hg
      fun u _ => by simp [lam, mul_assoc]]
end SolubleTowers.DeepCharacterCliffordTheory
namespace SolubleTowers.N
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement SolubleTowers.DeepCharacterCliffordTheory
theorem cliffU : CliffU := DeepCharacterCliffordTheory.cliffU
theorem invU : InvariantsOfInductionProduct := DeepCharacterCliffordTheory.invariantsOfInductionProduct_holds
theorem cliffE : CliffE := by
  intro F K _ _ h F₁ N _ _ ψ P m n V Θ₁ G₁ sj L ⟨N₁, f₁, tr⟩ hP D S S₁ l e
  obtain ⟨σ, ⟨N₂, f₂, sm⟩, hσ⟩ := S.1 P hP
  have := L.1
  obtain ⟨N', fd, le, st, -⟩ := CMBaseChange.exists_normalClosure_rat (N ⊔ (N₁ ⊔ N₂))
  have l0 : N ≤ N' := le_sup_left.trans le
  have g' : GalOver F N' := ⟨L.2.1.1.trans l0, fun g _ h hh => mem_Gal.2 fun x hx => by
    have e := mem_Gal.1 hh (g⁻¹ x) (st _ x hx)
    show g (h (g⁻¹ x)) = x
    rw [e]; exact g.apply_symm_apply x⟩
  have Λ : Lev F N N' ψ := ⟨⟨L.1, L.2.1, le_sup_left.trans L.2.2⟩, g', fd, l0,
    fun g hg => tr g (Gal_anti ((le_sup_left.trans le_sup_right).trans le) hg)⟩
  have hN : F₁ ≤ N := le_sup_right.trans L.2.2
  have ul : InertiaOfLevel N' P ≤ WW F P := u_le hP g'.1
  have gd : DeepCharacterClifford F N' n V P := ⟨hP, subgroupExtendByZero₃ (H := WW F P) σ, ⟨(dif_pos (one_mem _)).trans (map_one σ), fun a ha b hb => by
      simp only [subgroupExtendByZero₃, dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb)]; exact map_mul σ ⟨a, ha⟩ ⟨b, hb⟩,
    fun v hv => (dif_pos (ul hv)).trans (sm _ ⟨hv.1, Gal_anti g'.1 hv.2⟩
      (Gal_anti ((le_sup_right.trans le_sup_right).trans le) hv.2)), ul⟩, fun g hg => by
      refine (congrFun hσ g).trans ((dif_pos hg).trans ?_)
      simp only [subgroupExtendByZero₃, dif_pos hg]; rfl⟩
  refine ⟨Th N N' V ψ, fun t ht hQ => ?_, fun t ht u hu g => ?_, Th_ind Λ S G₁ S₁ hN e h sj gd D l⟩
  · have gq := gd.cj g' S.2.2 ht
    have r := Th_res Λ S G₁ S₁ hN e gq (Deep.cj L.2.1 D ht) (LevAt.cj l ht)
    refine ⟨?_, r, fun s hs g => isotypicSystem_conj Λ S gq h hs⟩
    obtain ⟨d, ρ, a, b⟩ := Th_rep Λ S gq h
    have c := congrFun r 1
    rw [characterSystem_apply_one S₁ hQ, restrictConjCharacter, subgroupExtendByZero₃, dif_pos (one_mem _), b, ch, subgroupExtendByZero₃, dif_pos (by simp)] at c
    obtain rfl : d = m := by
      have : (d : ℂ) = m := by
        rw [← c]
        have z : ∀ x : WW K (t • P), (x : G) = 1 → (d : ℂ) = (ρ x).trace := fun x hx => by
          rw [show x = 1 from Subtype.ext hx]; simp
        exact z _ (by simp)
      exact_mod_cast this
    exact ⟨ρ, ⟨N, L.1, fun g x y => a g ⟨x.1, y⟩⟩, b⟩
  · obtain ⟨d, ρ, a, b⟩ := Th_rep Λ S (gd.cj g' S.2.2 ht) h
    have hw := u_le (mx hP t) Λ.L.2.2 hu
    rw [b, ch, subgroupExtendByZero₃, subgroupExtendByZero₃]
    by_cases hg : g ∈ WW K (t • P)
    · rw [dif_pos hg, dif_pos (mul_mem hg hw)]
      exact congrArg Matrix.trace ((map_mul ρ ⟨g, hg⟩ ⟨u, hw⟩).trans (by rw [a ⟨u, hw⟩ hu, mul_one]))
    · rw [dif_neg hg, dif_neg (by rwa [mul_mem_cancel_right hw])]
end SolubleTowers.N
