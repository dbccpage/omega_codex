import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.CocycleValues.ThetaComparison
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.CocycleValues.Cocycle
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.CocycleValues.Staircase
noncomputable section
open Matrix Filter Topology NumberField
open scoped ComplexOrder
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Val
open Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {N d r : ℕ} {y : n → k} {φ : (n → k) → ℂ} {Γ : Type} [CommGroup Γ]
local notation "𝐞" => Z.K.emb X.Φ
open CechFormalProperties
variable {L L' : Submodule ℤ (n × X.Φ → ℂ)} {G G' : (n × X.Φ → ℂ) → ℂ}

theorem chain_length {ι : Type} (g : ι → Γ) {J t} (h : t ∈ (chain g J).support) : t.length = J.length + 1 := by
  have := chain_mem g (J := J) (S := (Finsupp.supported ℤ ℤ {t : List Γ | t.length = J.length + 1}).toAddSubgroup)
    fun t h => Finsupp.single_mem_supported ℤ (a := t) 1 h
  simp only [Finsupp.linearCombination_apply, Finsupp.smul_single_one, Finsupp.sum_single] at this
  exact this h

variable (X) in
def ext (φ : (n → k) → ℂ) : (n × X.Φ → ℂ) → ℂ := Function.extend (Z.K.emb X.Φ) φ 0

theorem ext_emb (x) : ext X φ (𝐞 x) = φ x := X.emb_injective.extend_apply _ _ _
theorem ext_off {z} (h : ¬ ∃ x, 𝐞 x = z) : ext X φ z = 0 := Function.extend_apply' _ _ _ h

theorem ext_ne {z} (h : ext X φ z ≠ 0) : ∃ x, 𝐞 x = z ∧ φ x ≠ 0 := by
  obtain ⟨x, rfl⟩ := not_not.1 (mt ext_off h); exact ⟨x, rfl, by rwa [ext_emb] at h⟩

theorem ext_add {a c} (h : ∀ x, φ (x + a) = c * φ x) (z) : ext X φ (z + 𝐞 a) = c * ext X φ z := by
  by_cases m : ∃ x, 𝐞 x = z
  · obtain ⟨x, rfl⟩ := m; rw [← map_add, ext_emb, ext_emb, h]
  · rw [ext_off m, ext_off fun ⟨x, e⟩ => m ⟨x - a, by simp [e]⟩, mul_zero]

theorem per_of (hL : X.IsLevel L) (h : ∀ᶠ a in tower X n N, ∀ z, G (z + 𝐞 a) = chr y a * G z) : Per L G := by
  obtain ⟨A, hA, -, h⟩ := exists_lat h
  obtain ⟨m, m0, hm⟩ := hL.lat.exists_nsmul (L' := A ⊓ stdLat X.Φ n) (by rw [tors_inf, hL.tors, hA.tors, X.isLevel_std.tors, Set.inter_self])
  obtain ⟨D, D0, hD⟩ := exists_int y
  refine ⟨D * m, by positivity, fun z a ha => ?_⟩
  have q := hm a ha
  obtain ⟨b, e⟩ := exists_emb hA q.1
  rw [← e] at q
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (R := ℤ) (L := ℚ) (x := y ⬝ᵥ D • b)
    (IsIntegral.sum _ fun i _ => by simpa [mul_assoc, mul_left_comm] using (hD i).mul (CechLocalCohomology.mem_std.1 q.2 i)))
  rw [mul_smul, ← e, ← map_nsmul, h _ (by rw [map_nsmul]; exact nsmul_mem q.1 _), chr, ← ht,
    Complex.exp_eq_one_iff.2 ⟨t, by simp [mul_comm]⟩, one_mul]

theorem exists_fun {s F} (hs : ∀ U ∈ s, IsChart X N U) (h : F ∈ rat (sec X N y s)) : ∃ G : (n × X.Φ → ℂ) → ℂ, F = G ∧
    (∀ z, den s z ≠ 0 → AnalyticAt ℂ G z) ∧ ∀ᶠ a in tower X n N, ∀ z, G (z + 𝐞 a) = chr y a * G z := by
  obtain ⟨c, m, θ, t, rfl⟩ := (mem_rat hs).1 h
  have t' := theta_pow (theta_den hs) m
  refine ⟨fun z => c * (θ z / (den s ^ m) z), rfl, fun z h => analyticAt_const.mul ((t.1 z).div (t'.1 z) (pow_ne_zero m h)), ?_⟩
  filter_upwards [t.2, t'.2] with a u v z
  rw [chr_zero, one_smul] at v
  rw [mul_left_comm, ← mul_div_assoc (chr y a), ← show _ = chr y a * θ z from congrFun u z, ← congrFun v z, shift_apply, shift_apply,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

variable (X) in
def back (γ : Tor r →* GL n k) : Tor r →* GL (n × X.Φ) ℂ := (X.gl.comp γ).comp invMonoidHom

theorem back_apply (γ : Tor r →* GL n k) (g) : back X γ g = X.gl (γ g⁻¹) := rfl

theorem back_cancel (γ : Tor r →* GL n k) (g i z) : (X.gl (γ (g * i))).val *ᵥ (back X γ g).val *ᵥ z = (X.gl (γ i)).val *ᵥ z := by
  rw [back_apply, mulVec_mulVec, ← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel_comm]

variable (y1 : ¬ Dvd X N y) (hφ : φ ∈ ball X N y) (van : Vanishes X φ) {γ : Tor r →* GL n k} (hγ : ∀ g, γ g ∈ sym X N y φ)
  (bd : ∃ D : ℕ, D ≠ 0 ∧ ∀ g i j, IsIntegral ℤ (D * (γ g).val i j))
include y1 hφ van hγ bd

theorem exists_setting : ∃ (K : Type) (_ : K) (w : K → ChartCandidate (n × X.Φ)), (∀ i, w i ∈ off X N φ) ∧ (∀ i, ‖X.ι ((w i).2 0)‖ = 1) ∧
    ∀ P : (n → k) → Prop, (∀ᶠ a in tower X n N, P a) → ∃ L, X.IsLevel L ∧ (∀ x, 𝐞 x ∈ L → P x) ∧
      Setting (back X γ) (dom fun i : Σ _ : K, Tor r => ChartCandidate.pull (X.gl (γ i.2)) (w i.1)) L (ext X (chr y)) (ext X φ) := by
  classical
  obtain ⟨A, hA, evA, cov⟩ := exists_cover hφ van
  choose w mem aff one ne using fun z : {z // ext X φ z = 0} => cov z fun x e => by rw [← z.2, ← e, ext_emb]
  have z0 : ext X φ 0 = 0 := by
    obtain ⟨B, -, -, h⟩ := exists_lat (van 0); rw [← map_zero 𝐞, ext_emb, h 0 (by simp)]
  refine ⟨{z // ext X φ z = 0}, ⟨0, z0⟩, w, mem, one, fun P hP => ?_⟩
  obtain ⟨L, hL, ev, h, st⟩ := exists_stable γ (fun g => (hγ g).1) bd
    (hP.and (evA.and ((ball_per hφ).and (eventually_all.2 fun i => chr_congr (hγ (gen i)).2.1))))
  have all {Q : _ → Prop} (h : ∀ x, 𝐞 x ∈ L → Q (𝐞 x)) : ∀ a ∈ L, Q a := fun a ha => by obtain ⟨x, rfl⟩ := exists_emb hL ha; exact h x ha
  have ca (a) := ext_add (X := X) fun x => (chr_add (y := y) x a).trans (mul_comm _ _)
  have inv (g) : ∀ a ∈ L, ext X (chr y) ((X.gl (γ g)).val *ᵥ a) = ext X (chr y) a := by
    induction g using tor_ind with
    | gen i => exact all fun x hx => by rw [gl_emb, ext_emb, ext_emb, ← (h x hx).2.2.2 i, chr, chr, dotProduct_mulVec]
    | one => simp
    | mul a b u v => intro z hz; rw [map_mul, map_mul, Units.val_mul, ← mulVec_mulVec, u _ (st _ _ hz), v _ hz]
    | inv a u => intro z hz; rw [← u _ (st _ _ hz), mulVec_mulVec, map_inv, map_inv, Units.mul_inv, one_mulVec]
  refine ⟨L, hL, fun x hx => (h x hx).1, ⟨hL.lat, all fun x _ => by rw [ext_emb]; exact chr_ne x, all fun x _ => by rw [ext_emb]; exact ca x,
    per_of (N := N) hL (.of_forall ca)⟩, ?_, fun g a ha => ⟨st _ a ha, inv _ a ha⟩, all fun x hx => by rw [ext_emb]; exact ext_add (h x hx).2.2.1,
    ?_, fun g z => ?_, z0, fun g i e => mul_eq_right.1 (congrArg Sigma.snd e), fun i => ?_, fun i e => ?_,
    fun g i z hz => (congrArg (w i.1).2 (back_cancel γ g i.2 z)).trans_ne hz, fun z => ⟨fun ⟨i, hi⟩ => by_contra fun c => ?_, fun hz => ?_⟩⟩
  · obtain ⟨a, u, v⟩ := ((chr_nontrivial y1).and_eventually ev).exists; exact ⟨_, v, by rwa [ext_emb]⟩
  · obtain ⟨s, u, v⟩ := ball_reps hφ hL
    refine ⟨s.image 𝐞, Finset.forall_mem_image.2 fun x hx => ⟨hL.tors.ge ⟨x, rfl⟩, by rw [ext_emb]; exact u x hx⟩, fun z hz => ?_⟩
    obtain ⟨x, rfl, hx⟩ := ext_ne hz; simpa using v x hx
  · by_cases m : ∃ x, 𝐞 x = z
    · obtain ⟨x, rfl⟩ := m; rw [back_apply, gl_emb, ext_emb, ext_emb, (hγ _).2.2]
    · rw [ext_off m, ext_off fun ⟨x, e⟩ => m ⟨(γ (g * 1)).val *ᵥ x, by rw [← gl_emb, e, back_cancel]; simp⟩]
  · obtain ⟨H, pol, θ, m, e⟩ := (aff i.1).mono hL.lat (all fun x hx => (h x hx).2.1)
    exact ⟨_, ⟨hL.lat, posDef_pullbackHermitianForm (mulVec_injective_of_isUnit (Units.isUnit _)) pol.pos,
      fun a ha b hb => by rw [herm_pullbackHermitianForm]; exact pol.even _ (st i.2 a ha) _ (st i.2 b hb)⟩, _, comp_mem_theta m _ (st i.2),
      Set.ext fun z => Set.ext_iff.1 e _⟩
  · simp only [ChartCandidate.pull, mulVec_zero] at e; simpa [e] using one i.1
  · obtain ⟨x, rfl, hx⟩ := ext_ne c; exact hi ((off_pull (hγ i.2) (mem i.1)).2 x hx)
  · exact ⟨⟨⟨z, hz⟩, 1⟩, by simpa [dom, ChartCandidate.pull] using ne ⟨z, hz⟩⟩

theorem kuhn_value (ne : φ ≠ 0) (o : Fin (r + 1) ≃ n × X.Φ) {I : Type} [MulAction (Tor r) I] (e : I → ChartCandidate (n × X.Φ)) (π : ChartCandidate (n × X.Φ) → I)
    (he : ∀ i, e i ∈ off X N φ) (πe : ∀ i, π (e i) = i) (eπ : ∀ U ∈ off X N φ, e (π U) = U) (sm : ∀ g i, e (g • i) = ChartCandidate.pull (X.gl (γ g)) (e i))
    {c : List I → Fn (n × X.Φ)} (eq : Equivariant (rep (X.gl.comp γ)) c) (cyc : ∀ s, cob c s = 0)
    (mem : ∀ s, c s ∈ rat (sec X N y (s.map e))) (pole : ∀ x, Pole (𝐞 x) o (off X N φ) (fun s => c (s.map π)) (φ x))
    {v : Module.Basis (Fin (r + 1)) ℂ (n × X.Φ → ℂ)} (diag : ∀ g, IsDiag v (X.gl (γ g))) {H : Matrix _ _ ℂ} (pos : H.PosDef) :
    ∃ x : I, ‖X.ι ((e x).2 0)‖ = 1 ∧ ∀ m, (∀ g, (X.gl (γ g)).val.det ^ (m + 1) = 1) → ∀ ε : Fn (n × X.Φ) →+ ℂ,
      (∀ G, AnalyticAt ℂ G 0 → ε (Germ.ofFun G) = jet v m G) → (-1) ^ (r + 1) * ε (steps gen c x (.finRange r) []) =
        ∑ π : Equiv.Perm (Fin r), (π.sign : ℤ) * gauss (fun a => pullbackHermitianForm (X.gl (γ (.ofAdd (kuhn 0 π (o.symm a).rev)))).val H)
          fun l t => ext X φ l * (∏ σ, t ⬝ᵥ v σ) ^ m := by
  obtain ⟨K, k₀, w, hw, one, set⟩ := exists_setting y1 hφ van hγ bd
  obtain ⟨w, rfl⟩ : ∃ w' : K → I, (fun i => e (w' i)) = w := ⟨_, funext fun i => eπ _ (hw i)⟩
  simp only [← sm] at set
  refine ⟨w k₀, one k₀, fun m det ε hε => ?_⟩
  choose G hG an per using fun s => exists_fun (List.forall_mem_map.2 fun i _ => (he i).1) (mem s)
  obtain ⟨L, hL, fix, S⟩ := set _ ((chain gen (.finRange r)).support.eventually_all.2 fun t _ => per (t.map (· • w k₀)))
  let f (i : Σ _ : K, Tor r) := i.2 • w i.1
  have an (s z) (h : z ∈ meet (dom fun i => e (f i)) s) : AnalyticAt ℂ (G (s.map f)) z := an _ _ (by rw [List.map_map]; exact den_ne h)
  have ae {G G' : (n × X.Φ → ℂ) → ℂ} {z} (a : AnalyticAt ℂ G z) (b : AnalyticAt ℂ G' z) (h : (G : Fn (n × X.Φ)) = G') : G z = G' z :=
    CechLocalCohomology.eq_of_ae a.continuousAt b.continuousAt ((Germ.coe_eq.1 h).filter_mono inf_le_right)
  have simple : IsSimple o (back X γ) (dom fun i => e (f i)) (ext X φ) fun s => G (s.map f) := by
    refine ⟨an, fun g s z h => ?_, fun s z h => ?_, fun x hx K _ j => ?_⟩
    · refine ae (analyticAt_const.fun_mul (analytic_pull (an (s.map (g • ·)) _ (List.forall_mem_map.2 fun i m => S.smul g i z (h i m))))) (an s z h) ?_
      rw [← pull_coe, ← hG, ← hG]
      exact (eq g⁻¹ _).symm.trans (by simp [f, Function.comp_def, Sigma.smul_def, Sigma.map, mul_smul])
    · refine ae (der_cob [] fun t l => an t z (meet_anti l h)).1 analyticAt_const ((map_cob (Germ.coeAddHom (M := ℂ) (residual (n × X.Φ → ℂ))) _ _).trans ?_)
      exact (cob_congr fun t _ _ => (hG _).symm).trans ((cob_map _ _ _).symm.trans (cyc _))
    · obtain ⟨x, rfl, -⟩ := ext_ne hx
      rw [ext_emb] at hx ⊢
      exact simple_of ((pole x).poleAt fun U h => ok_of_isChart h.1) hx (fun i => e (f (j i))) (fun _ => he _) (fun _ => ok_of_isChart (he _).1)
        (fun s z h => an _ z (List.forall_mem_map.2 h)) fun s => by simp only [← hG, List.map_map, Function.comp_def, πe]
  obtain ⟨β, β0, βs, q⟩ := S.compare (v := v) (H := fun i => pullbackHermitianForm (X.gl (γ i.2)).val H) r.succ_ne_zero
    ((Function.ne_iff.1 ne).elim fun x h => ⟨𝐞 x, by rwa [ext_emb]⟩) simple (fun s => per_of hL (per _))
    (fun g => diag g⁻¹) (fun g => det g⁻¹) ⟨fun i => posDef_pullbackHermitianForm (mulVec_injective_of_isUnit (Units.isUnit _)) pos,
      fun g i z z' => by rw [herm_pullbackHermitianForm, herm_pullbackHermitianForm]; exact congr(herm H $(back_cancel γ g i.2 z) $(back_cancel γ g i.2 z'))⟩
  generalize (fun l t => ext X φ l * (∏ σ, t ⬝ᵥ v σ) ^ m) = α at q ⊢
  let F : List (Tor r) → ℂ := Function.extend .ofFn (fun t : Fin (r + 1) → _ => gauss (fun a => pullbackHermitianForm (X.gl (γ (t (o.symm a)))).val H) α) 0
  have hF (t : Fin (r + 1) → _) : F (.ofFn t) = _ := List.ofFn_injective.extend_apply _ _ t
  have a := chain_cob gen (β := fun t => β (t.map (Sigma.mk k₀))) (fun g s => by rw [← βs g (s.map _), List.map_map, List.map_map]; rfl) β0 (.finRange r)
  have b := chain_kuhn gen id F fun t h => by
    by_cases m : ∃ u : Fin (r + 1) → _, List.ofFn u = t; swap
    · exact Function.extend_apply' _ _ _ m
    obtain ⟨t, rfl⟩ := m
    obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.1 (mt List.nodup_ofFn.2 h)
    have (l : n × X.Φ → ℂ) : (Matrix.of fun a => pullbackHermitianForm (X.gl (γ (t (o.symm a)))).val H *ᵥ l).det = 0 :=
      det_zero_of_row_eq (o.injective.ne ne) (by ext; simp [e])
    rw [hF]; simp only [gauss, gaussAt, this, mul_zero, tsum_zero, MeasureTheory.integral_zero]
  refine Eq.trans ?_ ((congr($b + $a).trans (add_zero _)).trans (Finset.sum_congr rfl fun π _ => ?_))
  · simp only [steps, List.ofFn_id, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨t, rfl⟩ := exists_ofFn (d := r + 1) (s := t) (by simpa using chain_length gen ht)
    have := q (fun i => ⟨k₀, t i⟩) fun a ha z => by
      obtain ⟨a, rfl⟩ := exists_emb hL ha
      have := fix a ha _ ht z
      rw [List.map_ofFn] at this ⊢; rwa [ext_emb]
    rw [← hε _ (an _ 0 fun i _ => S.mem i), ← hG, List.map_ofFn] at this
    rw [map_zsmul, mul_smul_comm, ← smul_add, hF, ← cob_map, List.append_nil, List.map_ofFn, List.map_ofFn]
    exact congrArg _ this
  · have (i : Fin (r + 1)) : (∏ k : Fin r, if k.1 < i.1 then gen ((id ∘ π) k) else 1) = .ofAdd (kuhn 0 π i) :=
      Multiplicative.toAdd.injective (funext (π.surjective.forall.2 fun j => by
        rw [toAdd_prod, Finset.sum_apply, Fintype.sum_eq_single j fun k h => by split_ifs <;> simp [gen, h]]
        split_ifs with h <;> simp [gen, kuhn, h]))
    rw [hF, zsmul_eq_mul]; simp only [this]

end ArtinSoluble.C.Zeta.EisensteinKronecker.Val
