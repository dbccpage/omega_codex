import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.EigenvalueGenerators
import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Realisation
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.GeneratedSubfields

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Bound.Field

open CategoryTheory Limits GaussianFoundations.Laurent Grand Grand.Variety Hall
open GaussianFoundations (Site)
open RamanujanBound (len rank SemiLength Length IsHard)
open QuaternionForms (NRing)

variable {K R 𝔄 E V J ι κ : Type} [OpField K] [OpField R] [NRing 𝔄] [AddCommGroup E] [Module ℚ E] [Fintype J] {C C' : Type*} [Category C] [Abelian C] [SemiLength C]
  [Category C'] [Abelian C'] [SemiLength C'] {X : C} {Z : C'} {W : Words K 𝔄} {ρ : 𝔄 →+* End X} {Y : Pads K E} {S Q : Set Site} {deg : V → Val E → ℝ} {u v w : V}
  {D : Val E → ℝ} {t δ ε : ℝ} {s : J → Y.Lim} {ω : ι → End X}

theorem mixed_comp (i : κ → ι) (g f) : mixed ρ (fun k => ω (i k)) g f = mixed ρ ω g (FreeRing.map (Sum.map id i) f) := by
  rw [← RingHom.comp_apply]; congr 1
  exact FreeRing.hom_ext (by rintro (a | i) <;> simp)

theorem corank_le_of_hom [IsHard (GaussianFoundations.Laurent.lin R)] {j : K →ₒ R} {M M' : SecMod Y j S deg} {τ : R →+* End Z} {φ} (hom : M.IsHom M' τ φ) (onto : SecMod.OntoAt M M' τ φ w)
    {A A' : J → R} (pad : ∀ l, Padded Y D t δ (s l)) (lo : t • Y.H ≤ deg v - deg u) (hi : D + t • Y.H ≤ deg w - deg u) (gen : M.Generates u v δ ε)
    (acts : ∀ l, M.Acts u v w (s l) (A l) δ ε) (acts' : ∀ l, M'.Acts u v w (s l) (A' l) δ ε) (into : ∀ l, M.one w * A l = A l) (on : ∀ l, A l * M.one v = A l)
    (cQ : Q.Countable) (dQ : Disjoint S Q) {σ : R →+* End X} (one : len X = 1) {e : End X} {c c' : J → End X} (we : ActsOn σ σ Q e) (wc : ∀ l, ActsOn σ σ Q (c l))
    (wc' : ∀ l, ActsOn σ σ Q (c' l)) (pos : 0 < ε) : corank σ e c c' (M'.one w) A' ≤ corank σ e c c' (M.one w) A + (1 + 4 * Fintype.card J) * ε := by
  obtain ⟨ψ, o, corner, big, near⟩ := hom.exists_near_of_acts (cond · w v) (fun _ => u) (fun _ => false) (fun _ => true) pad (fun _ => lo) (fun _ => hi)
    (fun _ => gen) acts acts' cQ dQ pos
  have sz (x) : size (σ x) = ‖x‖ := by rw [size, RamanujanBound.rank_action, one, one_mul]
  have comm {f : End X} (h : ActsOn σ σ Q f) (b) : Commute f (σ (ψ b)) := h _ (o.apply b)
  have own {f : End X} (h : ActsOn σ σ Q f) : Commute f (σ (M.one w)) := h _ ((M.lies_one w).mono dQ.subset_compl_right)
  obtain ⟨P, hP⟩ : ∃ P : (J → R) → End X, ∀ A, ∑ l, c' l * σ (A l) * c l = P A := ⟨_, fun _ => rfl⟩
  have left {x} (h : ∀ l, Commute (c' l) (σ x)) : σ x * P A = P fun l => x * A l := by
    simp only [← hP, Finset.mul_sum, map_mul, mul_assoc, (h _).left_comm]
  have fix : σ (M.one w) * P A = P A := by rw [left fun l => own (wc' l)]; simp only [into]
  have err : size (e * (σ (ψ true) * P A - P A' * σ (ψ false))) ≤ Fintype.card J * (4 * ε) := by
    have : σ (ψ true) * P A - P A' * σ (ψ false) = ∑ l, c' l * σ (ψ true * A l - A' l * ψ false) * c l := by
      rw [left fun l => comm (wc' l) _]
      simp only [← hP, Finset.sum_mul, map_mul, map_sub, mul_sub, sub_mul, mul_assoc, (comm (wc _) _).eq, Finset.sum_sub_distrib]
    rw [this]
    refine (RamanujanBound.rank_comp_le_left ..).trans ((RamanujanBound.rank_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ (4 * ε) fun l _ => ?_).trans (by simp)))
    refine (RamanujanBound.rank_comp_comp_le ..).trans ((sz _).trans_le ?_)
    have k : ψ false * M.one v = _ := (corner false).2
    simpa only [Bool.cond_false, sub_mul, mul_assoc, on, k] using near l
  have a := size_frobenius (σ (ψ true)) (e * σ (M.one w)) (P A)
  have b := size_frobenius e (σ (M'.one w)) (σ (ψ true))
  obtain ⟨k, k'⟩ : M'.one w * ψ true = _ ∧ ψ true * M.one w = _ := corner true
  simp only [mul_assoc, fix, ← (comm we _).left_comm, ← map_mul, k, k', sz] at a b
  have d : size (e * (σ (ψ true) * P A)) - size (e * (P A' * σ (ψ false))) ≤ size (e * (σ (ψ true) * P A - P A' * σ (ψ false))) := by
    rw [mul_sub]; exact (le_abs_self _).trans (RamanujanBound.abs_rank_sub_le ..)
  have f := size_mul_le (e * P A') (σ (ψ false))
  have g := le_of_mul_le_mul_left (onto.2.trans (big true)) onto.1
  rw [mul_assoc] at f
  simp only [corank, hP]
  change size (e * _) - size (e * _) ≤ size (e * _) - size (e * _) + _
  linarith

variable (M M' : Letter Y W S deg)

theorem IsEigen.exists_field {𝒰} (eig : IsEigen ρ 𝒰) (mix : IsMixture ρ) (wild : IsWild ρ Q ω) : ∃ (R : Type) (_ : OpField R) (T : 𝔄 →+* R) (h : IsField ρ 𝒰 T),
    (∃ (D : Type) (_ : SmallCategory D) (_ : Abelian D) (_ : Length D) (Z : D) (σ : R →+* End Z) (ω' : ι → End Z),
      (∀ i, ActsOn σ σ Q (ω' i)) ∧ ∀ f, size (mixed (σ.comp T) ω' 1 f) = share ρ 𝒰 (mixed ρ ω 1 f)) ∧
    ∃ (D : Type) (_ : SmallCategory D) (_ : Abelian D) (_ : Length D) (Z : D) (τ : R →+* End Z) (φ : V → End Z),
      (h.secMod M).IsHom (h.secMod M') τ φ ∧ ∀ v, M.Dominates ρ M' v → SecMod.OntoAt (h.secMod M) (h.secMod M') τ φ v := by
  obtain ⟨F, φ, comm, onto⟩ := M.exists_surjection ρ M'
  have mφ : φ ∈ wildOn (mapAction ρ F.J.toFunctor) S := mem_wildOn.2 fun x o => (comm (x, x) (Subring.subset_closure (.inl ⟨rfl, o⟩))).symm
  have mω (i) : mapAction (.id _) F.J.toFunctor (ω i) ∈ wildOn (mapAction ρ F.J.toFunctor) Q := mem_wildOn.2 fun x o =>
    (mem_wildOn.1 (wild.mem i) x o).map (mapAction (.id _) F.J.toFunctor)
  have old (g f) : share (mapAction ρ F.J.toFunctor) 𝒰 (mixed (mapAction ρ F.J.toFunctor) (fun i => mapAction (.id _) F.J.toFunctor (ω i)) g f) =
    share ρ 𝒰 (mixed ρ ω g f) := by rw [mixed_map, share_map]
  have word (x) : share (mapAction ρ F.J.toFunctor) 𝒰 (mapAction ρ F.J.toFunctor x) = share ρ 𝒰 (ρ x) := share_map F.J (ρ x)
  obtain ⟨Ω, rfl, hΩ⟩ : ∃ Ω : Option ι → End (F.J.obj X), Ω none = φ ∧ ∀ i, mapAction (.id _) F.J.toFunctor (ω i) = Ω (some i) :=
    ⟨(·.elim φ fun i => mapAction (.id _) F.J.toFunctor (ω i)), rfl, fun _ => rfl⟩
  simp only [hΩ] at mω old
  generalize mapAction ρ F.J.toFunctor = ρ₁ at *
  obtain ⟨D, _, _, _, Z, σ, Ω', same⟩ := exists_action (ω := Ω) eig.le (M.countable.union wild.countable)
    (Option.forall.2 ⟨wildOn_mono Set.subset_union_left mφ, fun i => wildOn_mono Set.subset_union_right (mω i)⟩)
  have sz (x) : size (σ x) = share ρ 𝒰 (ρ x) := by simpa [word] using same 1 (.of (.inl x))
  have one : len Z = 1 := by simpa only [map_one, size_one, eig.share_one] using sz 1
  have mem {U i} (m : Ω i ∈ wildOn ρ₁ U) : Ω' i ∈ wildOn σ U := mem_wildOn.2 fun x o => sub_eq_zero.1 <| RamanujanBound.rank_eq_zero_iff.1 <| by
    have := same 1 (.of (.inl x) * .of (.inr i) - .of (.inr i) * .of (.inl x))
    simp only [map_sub, map_mul, mixed_word, mixed_wild, one_smul, (mem_wildOn.1 m x o).eq, sub_self, share_zero] at this
    exact this
  obtain ⟨R, _, T, smul, norm, host⟩ := (eig.isPure mix W sz).exists_field W
  have h : IsField ρ 𝒰 T := ⟨eig, smul, fun x => by rw [← sz, ← one_mul ‖T x‖, ← one]; exact (norm x).symm⟩
  replace host {κ : Type} {U : Set Site} (c : U.Countable) (i : κ → Option ι) (m : ∀ k, Ω (i k) ∈ wildOn ρ₁ U) :
      ∃ (D : Type) (_ : SmallCategory D) (_ : Abelian D) (_ : Length D) (Z : D) (τ : R →+* End Z) (ω' : κ → End Z), (∀ k, ActsOn τ τ U (ω' k)) ∧ ∀ f r,
        (∀ g : GaussianFoundations.Laurent.Sym, (∀ t ∈ U, g t = t) → share ρ₁ 𝒰 (mixed ρ₁ (fun k => Ω (i k)) g f) = r) → size (mixed (τ.comp T) ω' 1 f) = r := by
    obtain ⟨D, _, _, _, Z, τ, β, on, rk⟩ := host U c
    refine ⟨D, _, _, inferInstance, Z, τ, fun k => β ⟨_, mem (m k)⟩, fun k => on _, fun f r e => ?_⟩
    have := rk (FreeRing.map (Sum.map id fun k => ⟨_, mem (m k)⟩) f) r fun g fix => by
      rw [← e g fix, mixed_comp i, ← same, ← mixed_comp]; exact congrArg size (mixed_comp (ρ := σ) (ω := Subtype.val) _ g f).symm
    rw [mixed_comp (ω := β), mixed]; simp only [one_smul]; exact this
  refine ⟨R, _, T, h, ?_, ?_⟩
  · obtain ⟨D, _, _, _, Z, τ, ω', on, rk⟩ := host wild.countable some mω
    exact ⟨D, _, _, inferInstance, Z, τ, ω', on, fun f => rk f _ fun g fix => (old g f).trans (wild.share_symm eig fix f)⟩
  obtain ⟨D, _, _, _, Z, τ, φ, on, rk⟩ := host M.countable (fun _ : Unit => none) fun _ => mφ
  have one : len Z = 1 := by simpa only [map_one, size_one] using rk 1 1 fun g _ => by simpa only [map_one, eig.share_one] using word 1
  refine ⟨D, _, _, inferInstance, Z, τ, fun _ => φ (), ⟨fun _ => on (), fun {v w s} m => sub_eq_zero.1 (RamanujanBound.rank_eq_zero_iff.1 ?_)⟩, fun v dom => ⟨by simp [one], ?_⟩⟩
  · have := rk (.of (.inr ()) * .of (.inl (M.act v w s)) - .of (.inl (M'.act v w s)) * .of (.inr ())) 0 fun g fix => by
      simp only [map_sub, map_mul, mixed_word, mixed_wild, comm _ (M.mem_natural M' m fix), sub_self, share_zero]
    simp only [map_sub, map_mul, mixed_word, mixed_wild, one_smul] at this
    exact this
  · have := rk (.of (.inr ()) * .of (.inl (M.one v))) (share ρ₁ 𝒰 (ρ₁ (M'.one v) * Ω none)) fun g fix => by
      simp only [map_mul, mixed_word, mixed_wild]
      rw [← (M'.lies_one v).fixed fix]; exact congrArg _ (comm _ (M.mem_natural M' (one_mem_sections _) fix))
    simp only [map_mul, mixed_word, mixed_wild, one_smul] at this
    rw [one, one_mul]
    exact ((h.norm _).trans (word _).symm).trans_le ((share_onto (onto v dom)).trans this.ge)

variable {M M'} [IsHard (GaussianFoundations.Laurent.lin K)] (mix : IsMixture ρ) (wild : IsWild ρ Q ω) (dQ : Disjoint S Q) (dom : M.Dominates ρ M' w)
  (pad : ∀ l, Padded Y D t δ (s l)) (lo : t • Y.H ≤ deg v - deg u) (hi : D + t • Y.H ≤ deg w - deg u) (pos : 0 < ε)
include mix wild dQ dom pad lo hi pos

theorem corank_le_of_fields {A A' : J → 𝔄} (into : ∀ l, M.one w * A l = A l) (on : ∀ l, A l * M.one v = A l)
    (acts : ∀ {R : Type} [OpField R] {T : 𝔄 →+* R} {𝒰} (h : IsField ρ 𝒰 T),
      (M.Dominates ρ M' u → (h.secMod M).SmallJointImageWith u w δ ε → (h.secMod M').SmallJointImageWith u w δ ε) →
      (h.secMod M).Generates u v δ ε ∧ ∀ l, (h.secMod M).Acts u v w (s l) (T (A l)) δ ε ∧ (h.secMod M').Acts u v w (s l) (T (A' l)) δ ε) (e : ι) (c c' : J → ι) :
    corank ρ (ω e) (ω ∘ c) (ω ∘ c') (M'.one w) A' ≤ corank ρ (ω e) (ω ∘ c) (ω ∘ c') (M.one w) A + len X * ((1 + 4 * Fintype.card J) * ε) := by
  obtain z | big := (RamanujanBound.len_nonneg X).eq_or_lt'
  · have (f : X ⟶ X) : rank f = 0 := le_antisymm (z ▸ RamanujanBound.rank_le_src f) (RamanujanBound.rank_nonneg f)
    simp only [corank, this, z]; simp
  let O (o : 𝔄) : FreeRing (𝔄 ⊕ ι) := .of (.inr e) * .of (.inl o)
  let P (A : J → 𝔄) : FreeRing (𝔄 ⊕ ι) := .of (.inr e) * ∑ l, .of (.inr (c' l)) * .of (.inl (A l)) * .of (.inr (c l))
  choose U cU ex using fun k => wild.exactOff 1 (![O (M'.one w), P A', O (M.one w), P A] k)
  obtain ⟨𝒰, eig, le⟩ := mix.exists_eigen W big (Set.countable_iUnion cU) (fun k => (ex k).mono (Set.subset_iUnion U k)) ![1, -1, -1, 1]
  obtain ⟨R, _, T, h, ⟨_, _, _, _, Z, σ, ω', wω, same⟩, _, _, _, _, _, τ, φ, hom, onto⟩ := eig.exists_field M M' mix wild
  have : IsHard (GaussianFoundations.Laurent.lin R) := .map (h.const W).toLin.toEmb
  obtain ⟨gen, acts⟩ := acts h fun d => hom.calmWith (onto u d)
  have key := corank_le_of_hom hom (onto w dom) pad lo hi gen (fun l => (acts l).1) (fun l => (acts l).2)
    (fun l => (T.map_mul ..).symm.trans (congrArg T (into l))) (fun l => (T.map_mul ..).symm.trans (congrArg T (on l))) wild.countable dQ
    (by simpa only [map_one, size_one, eig.share_one] using same 1) (wω e) (fun l => wω (c l)) (fun l => wω (c' l)) pos
  simp only [← same] at le
  simp only [Fin.sum_univ_four, Matrix.cons_val, O, P, map_mul, map_sum, mixed_word, mixed_wild, one_smul, size, RingHom.comp_apply, Letter.one] at le
  simp only [corank, Function.comp_apply, SecMod.one, IsField.secMod_act, Letter.one] at key ⊢
  linarith [mul_le_mul_of_nonneg_left key big.le]

theorem corank_le (dom' : M.Dominates ρ M' u) (gen : M.Generates ρ u v δ ε) (calm : M.SmallJointImageWith ρ u w δ ε) (mem : ∀ l, s l ∈ Y.𝒜 (deg w - deg v)) (e : ι) (c c' : J → ι) :
    corank ρ (ω e) (ω ∘ c) (ω ∘ c') (M'.one w) (fun l => M'.act v w (s l)) ≤
      corank ρ (ω e) (ω ∘ c) (ω ∘ c') (M.one w) (fun l => M.act v w (s l)) + len X * ((1 + 4 * Fintype.card J) * ε) :=
  corank_le_of_fields mix wild dQ dom pad lo hi pos (fun l => by rw [Letter.one, M.act_mul (one_mem_sections _) (mem l), one_mul])
    (fun l => by rw [Letter.one, M.act_mul (mem l) (one_mem_sections _), mul_one])
    (fun h k => have c := h.calmWith calm pos.le; ⟨h.generates gen, fun l => ⟨c.acts (mem l), (k dom' c).acts (mem l)⟩⟩) ..

theorem corank_le_of_acts (gen : M.Generates ρ u v δ ε) {A A' : J → 𝔄} (into : ∀ l, M.one w * A l = A l) (on : ∀ l, A l * M.one v = A l) (acts : ∀ l, M.Acts ρ u v w (s l) (A l) δ ε)
    (acts' : ∀ l, M'.Acts ρ u v w (s l) (A' l) δ ε) (e : ι) (c c' : J → ι) :
    corank ρ (ω e) (ω ∘ c) (ω ∘ c') (M'.one w) A' ≤ corank ρ (ω e) (ω ∘ c) (ω ∘ c') (M.one w) A + len X * ((1 + 4 * Fintype.card J) * ε) :=
  corank_le_of_fields mix wild dQ dom pad lo hi pos into on (fun h _ => ⟨h.generates gen, fun l => ⟨h.acts (acts l) pos.le, h.acts (acts' l) pos.le⟩⟩) ..

theorem corank_le_of_secMod (dom' : M.Dominates ρ M' u) {j : K →ₒ R} (N : SecMod Y j S deg) (i : R →+* 𝔄) (same : ∀ v w s, M.act v w s = i (N.act v w s))
    (gen : N.Generates u v δ ε) (calm : N.SmallJointImageWith u w δ ε) (mem : ∀ l, s l ∈ Y.𝒜 (deg w - deg v)) (e : ι) (c c' : J → ι) :
    corank ρ (ω e) (ω ∘ c) (ω ∘ c') (M'.one w) (fun l => M'.act v w (s l)) ≤
      corank ρ (ω e) (ω ∘ c) (ω ∘ c') (M.one w) (fun l => M.act v w (s l)) + len X * ((1 + 4 * Fintype.card J) * ε) := by
  refine corank_le_of_fields mix wild dQ dom pad lo hi pos (fun l => by rw [Letter.one, M.act_mul (one_mem_sections _) (mem l), one_mul])
    (fun l => by rw [Letter.one, M.act_mul (mem l) (one_mem_sections _), mul_one]) (fun {_ _ T _} h k => ?_) ..
  have eq (v w s) : (h.secMod M).act v w s = T.comp i (N.act v w s) := congrArg T (same ..)
  have c : (h.secMod M).SmallJointImageWith u w δ ε := fun _ _ f y a b c =>
    let ⟨z, l, d⟩ := calm f y a b c; ⟨T.comp i z, by rwa [norm_act], fun n => eq .. ▸ map_dvd _ (d n)⟩
  exact ⟨fun σ a b => by simpa only [SecMod.one, eq, norm_act] using gen σ a b, fun l => ⟨c.acts (mem l), (k dom' c).acts (mem l)⟩⟩

end FormsAsCovers.Bound.Field
