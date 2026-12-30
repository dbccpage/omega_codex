import Gln.ArtinConjecture.AllFields.PatchedComplexes.CompletedBaseChange.Semilinear
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitMap
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat.Ex
open OperatorCalculus Function IsLocalRing Filter
variable {I Λ P : Type} {A M : I → Type} [∀ i, CommRing (A i)] [CommRing Λ] {𝒰 : Ultrafilter I} {x : (∀ i, A i) →+* Λ}
  [∀ i, AddCommGroup (M i)] [∀ i, Module (A i) (M i)] [AddCommGroup P] [Module Λ P] {π : (∀ i, M i) →ₛₗ[x] P} {𝔞 : ∀ i, Ideal (A i)} {𝔟 : Ideal Λ}

variable (𝒰 x 𝔞 𝔟) in
def Ultra : Prop := ∀ a, x a ∈ 𝔟 ↔ ∀ᶠ i in 𝒰, a i ∈ 𝔞 i

theorem Ultra.into (u : Ultra 𝒰 x 𝔞 𝔟) : Into x 𝔞 𝔟 := fun a h => (u a).2 (.of_forall h)

variable (x) in
def toPatched₂ (Y : ∀ i, OperatorCalculus.Cx (A i)) (n : ℤ) : (∀ i, (Y i).X n) →ₛₗ[x] (pat x Y).X n := CoefficientChange.one x ((OperatorCalculus.pi Y).X n)

theorem isTens_toPatched₂ (Y : ∀ i, OperatorCalculus.Cx (A i)) (n) : IsTens (toPatched₂ x Y n) := isTens_one x ((OperatorCalculus.pi Y).X n)

theorem d_toPatched₂ (Y : ∀ i, OperatorCalculus.Cx (A i)) (n k m) : ((pat x Y).d n k).hom (toPatched₂ x Y n m) = toPatched₂ x Y k fun i => ((Y i).d n k).hom (m i) := rfl

theorem map_toPatched₂ {Y Y' : ∀ i, OperatorCalculus.Cx (A i)} (f : ∀ i, Y i ⟶ Y' i) (n m) :
    ((patchedMap x f).f n).hom (toPatched₂ x Y n m) = toPatched₂ x Y' n fun i => ((f i).f n).hom (m i) := rfl

variable [IsLocalRing Λ] [IsNoetherianRing Λ] (h : IsLim 𝒰 x)
include h

theorem exists_filt : ∃ J : ∀ i, Ideal (A i), ∀ n : ℕ, Ultra 𝒰 x (J · ^ n) (maximalIdeal Λ ^ n) := by
  obtain ⟨r, g, hg, k⟩ := h.ker
  refine ⟨fun i => .span (Set.range (g · i)), fun n a => ?_⟩
  have e (i : I) : (Ideal.span (Set.range g) ^ n).map (Pi.evalRingHom A i) = Ideal.span (Set.range (g · i)) ^ n := by
    rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]; rfl
  rw [← hg, Set.range_comp, ← Ideal.map_span, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective x h.surj]
  refine ⟨fun ⟨b, hb, z⟩ => ((k (a - b)).1 (by simp [z]) n).mono fun i => (Submodule.sub_mem_iff_left _ ((e i).le (Ideal.mem_map_of_mem _ hb))).1,
    fun z => ⟨fun i => if a i ∈ Ideal.span (Set.range (g · i)) ^ n then a i else 0, ?_, h.congr (z.mono fun _ z => if_pos z)⟩⟩
  rw [← Ideal.mul_top (Ideal.span (Set.range g) ^ n)]
  refine CoefficientChange.pi_mem (M := A) ((Submodule.fg_span (Set.finite_range g)).pow n) _ fun i => (Ideal.mul_top _).ge ((e i).ge ?_)
  split_ifs with z
  exacts [z, zero_mem _]

theorem exists_diag {Q : ℕ → I → Prop} (e : ∀ n, ∀ᶠ i in 𝒰, Q n i) : ∃ ν : I → ℕ, ∀ n, ∀ᶠ i in 𝒰, n ≤ ν i ∧ Q (ν i) i := by
  obtain ⟨ν, hν⟩ := h.free
  refine ⟨fun i => Nat.findGreatest (Q · i) (ν i), fun n => ?_⟩
  filter_upwards [hν.eventually_ge_atTop n, e n] with i a b
  exact ⟨Nat.le_findGreatest a b, Nat.findGreatest_spec (P := (Q · i)) a b⟩

variable (π) in
theorem congr_vec {m m' : ∀ i, M i} (e : ∀ᶠ i in 𝒰, m i = m' i) : π m = π m' := by
  let u (i) : A i := if m i = m' i then 1 else 0
  have a : x u = 1 := (h.congr (b := 1) (e.mono fun _ z => if_pos z)).trans x.map_one
  have b : u • m = u • m' := funext fun i => by by_cases z : m i = m' i <;> simp [u, z]
  simpa [a] using congrArg π b

variable (π) in
theorem mem_of_into (le : Into x 𝔞 𝔟) {m : ∀ i, M i} (e : ∀ᶠ i in 𝒰, m i ∈ 𝔞 i • (⊤ : Submodule (A i) (M i))) : π m ∈ 𝔟 • (⊤ : Submodule Λ P) := by
  obtain ⟨r, g, hg, k⟩ := h.exists_gen (X := fun i => 𝔞 i) (f := fun _ a => a.1) fun a => le _ fun i => (a i).2
  obtain ⟨u, hu⟩ := Filter.skolem.1 (e.mono fun i z => (CoefficientChange.mem_iff_sum (g · i) _).1 (Submodule.smul_mono_left (fun a ha => k i ⟨a, ha⟩) z))
  rw [← congr_vec π h (m := ∑ k, g k • fun i => u i k) (m' := m) (by simpa using hu), map_sum]
  exact sum_mem fun k _ => by rw [map_smulₛₗ]; exact Submodule.smul_mem_smul (hg k) trivial

theorem IsTens.mem_iff (t : IsTens π) (u : Ultra 𝒰 x 𝔞 𝔟) (m) :
    π m ∈ 𝔟 • (⊤ : Submodule Λ P) ↔ ∀ᶠ i in 𝒰, m i ∈ 𝔞 i • (⊤ : Submodule (A i) (M i)) := by
  refine ⟨fun z => ?_, mem_of_into π h u.into⟩
  obtain ⟨r, a, w, e, k⟩ := t.exists_rel (β := fun _ : Unit => 1) (J := 𝔟) (m := fun _ => m) (h.surj.forall.2 fun a => ⟨fun _ => a, by simp⟩) (by simpa)
  filter_upwards [eventually_all.2 fun j => (u (a j ())).1 (by simpa using k j)] with i hi
  rw [e (), Finset.sum_apply]
  exact sum_mem fun j _ => Submodule.smul_mem_smul (hi j) trivial

theorem IsTens.complete (t : IsTens π) : IsAdicComplete (maximalIdeal Λ) P := by
  obtain ⟨J, hJ⟩ := exists_filt h
  have e (n : ℕ) := t.mem_iff h (hJ n)
  refine { haus' := fun v hv => ?_, prec' := fun f hf => ?_ }
  · obtain ⟨m, rfl⟩ := t.surjective h.surj v
    obtain ⟨ν, hν⟩ := exists_diag h fun n => (e n m).1 (SModEq.zero.1 (hv n))
    have le : Into x (fun i => J i ^ ν i) ⊥ := fun a ha => by
      rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal Λ) Ideal.IsPrime.ne_top']
      exact Ideal.mem_iInf.2 fun n => (hJ n a).2 ((hν n).mono fun i z => Ideal.pow_le_pow_right z.1 (ha i))
    simpa using mem_of_into π h le ((hν 0).mono fun _ z => z.2)
  · choose m hm using fun n => t.surjective h.surj (f n)
    simp only [← hm, SModEq.sub_mem, ← map_sub, e] at hf
    obtain ⟨ν, hν⟩ := exists_diag h fun n => (Set.finite_Iic n).eventually_all.2 fun k hk => @hf k n hk
    refine ⟨π fun i => m (ν i) i, fun n => ?_⟩
    rw [← hm, SModEq.sub_mem, ← map_sub, e]
    exact (hν n).mono fun i z => z.2 n z.1

theorem exists_relations (u : Ultra 𝒰 x 𝔞 𝔟) {κ : Type} [Fintype κ] (R : Submodule Λ (κ → Λ)) (le : ∀ v : κ → Λ, (∀ k, v k ∈ 𝔟) → v ∈ R) :
    ∃ (ι : Type) (_ : Fintype ι) (ρ : ι → κ → ∀ i, A i), (∀ l, (fun k => x (ρ l k)) ∈ R) ∧
      ∀ a : κ → ∀ i, A i, (fun k => x (a k)) ∈ R → ∀ᶠ i in 𝒰, ∃ c : ι → A i, ∀ k, a k i = ∑ l, c l * ρ l k i := by
  obtain ⟨r, g, hg, gen⟩ := h.exists_gen (X := fun i => 𝔞 i) (f := fun _ a => a.1) fun a => u.into _ fun i => (a i).2
  obtain ⟨n, ρ, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian R)
  choose s hs using h.surj
  refine ⟨Fin n ⊕ Fin r × κ, inferInstance, Sum.elim (fun l k => s (ρ l k)) fun l k => if l.2 = k then g l.1 else 0, ?_, fun a ha => ?_⟩
  · rintro (l | l)
    · exact Submodule.subset_span ⟨l, by simp [hs]⟩
    · exact le _ fun k => by by_cases z : l.2 = k <;> simp [z, hg]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ha
  filter_upwards [eventually_all.2 fun k => (u (a k - ∑ l, s (c l) * s (ρ l k))).1 (by simp [hs, ← congrFun hc k])] with i hi
  choose b hb using fun k => Ideal.mem_span_range_iff_exists_fun.1 (gen i ⟨_, hi k⟩)
  exact ⟨Sum.elim (fun l => s (c l) i) fun l => b l.2 l.1, fun k => by simp [Fintype.sum_prod_type, ite_apply, hb]⟩

variable {Λ' : Type} {B : I → Type} [∀ i, CommRing (B i)] [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] {y : (∀ i, B i) →+* Λ'}
  (h' : IsLim 𝒰 y) {φ : Λ →+* Λ'} (res : Surjective ((residue Λ').comp φ)) {ψ : ∀ i, A i →+* B i} (e : ∀ a, (y fun i => ψ i (a i)) = φ (x a))

omit h in
include res in
theorem exists_generators (n : ℕ) : ∃ (κ : Type) (_ : Fintype κ) (β : κ → Λ'), ∀ b, ∃ a : κ → Λ, ∑ k, φ (a k) * β k - b ∈ maximalIdeal Λ' ^ n := by
  induction n with
  | zero => exact ⟨Unit, inferInstance, 0, by simp⟩
  | succ n ih =>
    obtain ⟨κ, _, β, ih⟩ := ih
    obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal Λ' ^ n))
    refine ⟨Fin r ⊕ κ, inferInstance, Sum.elim g β, fun b => ?_⟩
    obtain ⟨a, ha⟩ := ih b
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hg.ge ha)
    choose s hs using fun k => res (-residue Λ' (c k))
    refine ⟨Sum.elim s a, ?_⟩
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_sub_assoc, ← hc, ← Finset.sum_add_distrib, ← add_mul, pow_succ']
    exact sum_mem fun k _ => Ideal.mul_mem_mul ((residue_eq_zero_iff _).1 (by rw [map_add]; exact eq_neg_iff_add_eq_zero.1 (hs k)))
      (hg.le (Submodule.subset_span ⟨k, rfl⟩))

include h' res e in
theorem bijective_compl {N : I → Type} {P' T : Type} [∀ i, AddCommGroup (N i)] [∀ i, Module (B i) (N i)] [AddCommGroup P'] [Module Λ' P']
    [AddCommGroup T] [Module Λ' T] {π' : (∀ i, N i) →ₛₗ[y] P'} {η : ∀ i, M i →ₛₗ[ψ i] N i} {θ : P →ₛₗ[φ] T} (t : IsTens π) (t' : IsTens π')
    (tη : ∀ i, IsTens (η i)) (tθ : IsTens θ) (F : T →ₗ[Λ'] P') (hF : ∀ m, F (θ (π m)) = π' fun i => η i (m i)) :
    Bijective (AdicCompletion.map (maximalIdeal Λ') F) := by
  obtain ⟨J, hJ⟩ := exists_filt h
  obtain ⟨J', hJ'⟩ := exists_filt h'
  suffices ∀ n : ℕ, (∀ v, F v ∈ maximalIdeal Λ' ^ n • (⊤ : Submodule Λ' P') → v ∈ maximalIdeal Λ' ^ n • (⊤ : Submodule Λ' T)) ∧
    ∀ w, ∃ v, F v - w ∈ maximalIdeal Λ' ^ n • (⊤ : Submodule Λ' P') from bijective_map F (fun n => (this n).1) (by simpa using (this 1).2)
  intro n
  obtain ⟨κ, _, β, gen⟩ := exists_generators res n
  obtain ⟨β, rfl⟩ := h'.surj.comp_left β
  have rel (a : κ → ∀ i, A i) (b) : ∑ k, φ (x (a k)) * y (β k) - y b ∈ maximalIdeal Λ' ^ n ↔ ∀ᶠ i in 𝒰, ∑ k, ψ i (a k i) * β k i - b i ∈ J' i ^ n := by
    simpa [e] using hJ' n (∑ k, (fun i => ψ i (a k i)) * β k - b)
  have vec (m : κ → ∀ i, M i) (w) : F (∑ k, y (β k) • θ (π (m k))) - π' w ∈ maximalIdeal Λ' ^ n • (⊤ : Submodule Λ' P') ↔
      ∀ᶠ i in 𝒰, ∑ k, β k i • η i (m k i) - w i ∈ J' i ^ n • (⊤ : Submodule (B i) (N i)) := by
    simpa [hF] using t'.mem_iff h' (hJ' n) (∑ k, β k • (fun i => η i (m k i)) - w)
  have G : ∀ᶠ i in 𝒰, ∀ b, ∃ a : κ → A i, ∑ k, ψ i (a k) * β k i - b ∈ J' i ^ n := los fun b => by
    obtain ⟨a, ha⟩ := gen (y b)
    obtain ⟨a, rfl⟩ := h.surj.comp_left a
    exact ((rel a b).1 ha).mono fun i z => ⟨_, z⟩
  refine ⟨fun v hv => ?_, (t'.surjective h'.surj).forall.2 fun w => ?_⟩
  swap
  · obtain ⟨m, hm⟩ := Filter.skolem.1 (G.mono fun i g => (tη i).exists_sum g (w i))
    exact ⟨_, (vec (fun k i => m i k) w).2 hm⟩
  obtain ⟨m, hm⟩ := tθ.exists_sum gen v
  obtain ⟨m, rfl⟩ := (t.surjective h.surj).comp_left m
  have z := (vec m 0).1 (by simpa using add_mem (CoefficientChange.map_mem F (J := maximalIdeal Λ' ^ n) (fun _ z => z) hm) hv)
  have loc : maximalIdeal Λ ^ n ≤ (maximalIdeal Λ' ^ n).comap φ := by
    rw [← eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ res), ← RingHom.comap_ker, ker_residue]
    exact Ideal.le_comap_pow φ n
  let l : (κ → Λ) →ₛₗ[φ] Λ' := ⟨⟨fun a => ∑ k, φ (a k) * y (β k), by simp [add_mul, Finset.sum_add_distrib]⟩, by simp [Finset.mul_sum, mul_assoc]⟩
  obtain ⟨ι, _, ρ, hρ, all⟩ := exists_relations h (hJ n) (Submodule.comap l (maximalIdeal Λ' ^ n)) fun v hv =>
    Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (loc (hv k))
  have R : ∀ᶠ i in 𝒰, ∀ a : κ → A i, ∑ k, ψ i (a k) * β k i ∈ J' i ^ n → ∃ c : ι → A i, ∀ k, a k = ∑ l, c l * ρ l k i :=
    los fun a => Ultrafilter.eventually_imp.2 fun z => all (fun k i => a i k) (by simpa [l] using (rel (fun k i => a i k) 0).2 (by simpa using z))
  have : ∀ᶠ i in 𝒰, ∃ w : ι → M i, ∀ k, m k i = ∑ l, ρ l k i • w l := by
    filter_upwards [G, R, z] with i G R z
    obtain ⟨r, a, w, h₁, h₂⟩ := (tη i).exists_rel G (m := (m · i)) (by simpa using z)
    choose c hc using fun j => R _ (h₂ j)
    refine ⟨fun l => ∑ j, c j l • w j, fun k => ?_⟩
    simp only [h₁, hc, Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm]
    exact Finset.sum_comm
  obtain ⟨w, hw⟩ := Filter.skolem.1 this
  have (k : κ) : π (m k) = π (∑ l, ρ l k • fun i => w i l) := congr_vec π h (hw.mono fun i z => by simp [z])
  refine (Submodule.sub_mem_iff_right _ ?_).1 hm
  simp only [comp_apply, this, map_sum, map_smulₛₗ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact sum_mem fun l _ => by simp only [← Finset.sum_smul, mul_comm (y _)]; exact Submodule.smul_mem_smul (hρ l) trivial

theorem toPatched₂_surjective (Y : ∀ i, OperatorCalculus.Cx (A i)) (n) : Surjective (toPatched₂ x Y n) := (isTens_toPatched₂ Y n).surjective h.surj

theorem toPatched₂_mem (u : Ultra 𝒰 x 𝔞 𝔟) (Y : ∀ i, OperatorCalculus.Cx (A i)) (n m) :
    toPatched₂ x Y n m ∈ 𝔟 • (⊤ : Submodule Λ ((pat x Y).X n)) ↔ ∀ᶠ i in 𝒰, m i ∈ 𝔞 i • (⊤ : Submodule (A i) ((Y i).X n)) := (isTens_toPatched₂ Y n).mem_iff h u m

theorem isAdicComplete_pat (Y : ∀ i, OperatorCalculus.Cx (A i)) (n) : IsAdicComplete (maximalIdeal Λ) ((pat x Y).X n) := (isTens_toPatched₂ Y n).complete h

include h' res e in
theorem exists_lift_patched_completedBaseChange [IsAdicComplete (maximalIdeal Λ') Λ'] {Y : ∀ i, OperatorCalculus.Cx (A i)} {Y' : ∀ i, OperatorCalculus.Cx (B i)} (L : ∀ i, OperatorCalculus.Lift (ψ i) (Y i) (Y' i))
    (hL : ∀ i, (L i).C = OperatorCalculus.tens (ψ i)) :
    ∃ M : OperatorCalculus.Lift φ (pat x Y) (pat y Y'), M.C = hat φ ∧ ∀ f, M.map (patchedMap x f) = patchedMap y fun i => (L i).map (f i) := by
  choose η t hd hf using fun i => exists_semilinear (L i) (hL i)
  have (n : ℤ) : ∃ H : (pat x Y).X n →ₛₗ[φ] (pat y Y').X n, ∀ m, H (toPatched₂ x Y n m) = toPatched₂ y Y' n fun i => η i n (m i) := by
    let _ := Module.compHom ((pat y Y').X n) φ
    obtain ⟨k, hk⟩ := (isTens_toPatched₂ (x := x) Y n).lift ((pat y Y').X n) ⟨⟨fun m => toPatched₂ y Y' n fun i => η i n (m i), fun a b => by
      rw [← map_add]; exact congrArg _ (funext fun i => map_add (η i n) _ _)⟩, fun a m => by
      change toPatched₂ y Y' n _ = φ (x a) • toPatched₂ y Y' n _
      rw [← e, ← map_smulₛₗ]; exact congrArg _ (funext fun i => (η i n).map_smulₛₗ _ _)⟩
    exact ⟨⟨k.toAddHom, k.map_smul⟩, hk⟩
  choose H hH using this
  obtain ⟨M, hM, k⟩ := exists_hat H (fun n k => (toPatched₂_surjective h Y n).forall.2 fun m => by simp only [d_toPatched₂, hH, hd]) (isAdicComplete_pat h' Y')
    fun n F hF => bijective_compl h h' res e (isTens_toPatched₂ Y n) (isTens_toPatched₂ Y' n) (t · n) (isTens_one φ _) F fun m => (hF _).trans (hH n m)
  exact ⟨M, hM, fun f => k _ _ fun n => (toPatched₂_surjective h Y n).forall.2 fun m => by
    rw [map_toPatched₂, hH, hH]; exact congrArg (toPatched₂ y Y' n) (funext fun i => hf i _ n _)⟩

end ArtinAllFields.Pat.Ex
