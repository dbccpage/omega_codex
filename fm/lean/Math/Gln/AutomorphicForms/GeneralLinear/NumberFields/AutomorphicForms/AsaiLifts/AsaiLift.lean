import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.AsaiRepresentation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Statement

open NumberField Filter RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open SemidirectProduct (inl inr)
open Function (minimalPeriod)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open GeneralLinearForms.Main.Top AsaiTensorInduction

namespace AsaiLift
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] {m : ℕ} {c : Gal(E/K)}

variable (K) in
@[reducible] def dat {f : RealIsobaricSum E} {δ : Sys E} (h : Has f δ) : Datum K E := one (X := Gal(E/K)) (fun x => (x : E →+* E)) (fun _ _ _ => rfl) h

theorem below_one (w : Pl E) : below ((1 : Gal(E/K)) : E →+* E) w = w := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun _ => Iff.rfl)
theorem below_fr {w : Pl E} {n : ℕ} (hn : 0 < n) {σ : Gal(E/K)} (h : IsFr w n σ) : below (σ : E →+* E) w = w :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun y => by
    show σ • y ∈ w.asIdeal ↔ _
    rw [← w.isPrime.pow_mem_iff_mem n hn (r := y), ← Ideal.add_mem_iff_right _ (b := y ^ n) (h y), sub_add_cancel])
theorem below_gal (w : Pl E) (σ : Gal(E/K)) : below (σ : E →+* E) w = Hk.gal σ⁻¹ w :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun y => (Ideal.mem_inv_pointwise_smul_iff (a := σ) (S := w.asIdeal) (x := y)).symm)
theorem dvd_of_one {w : Pl E} {k : ℕ} (h : IsFr w (placeAbsNorm₂ (w.under (𝓞 K)) ^ k) (1 : Gal(E/K))) : w.asIdeal.inertiaDeg (𝓞 K) ∣ k :=
  (s_fr E E).dvd w 1 (placeAbsNorm₂ (w.under (𝓞 K))) _ k ((congrArg placeAbsNorm₂ (below_one (K := K) w)).trans (placeNorm_eq_pow_inertiaDeg w).2) h

theorem two (d : Module.finrank K E = 2) (hc : c ≠ 1) : IsGalois K E ∧ Fintype.card Gal(E/K) = 2 ∧ ∀ σ : Gal(E/K), σ = 1 ∨ σ = c := by
  have := (s_SolubleTowerLemmas_St_q2 K E d).1
  have n := (IsGalois.card_aut_eq_finrank K E).trans d
  exact ⟨this, Nat.card_eq_fintype_card.symm.trans n, fun σ => or_iff_not_imp_left.2 fun h => ((Nat.card_eq_two_iff' 1).1 n).unique h hc⟩

variable {f : RealIsobaricSum E} {δ : Sys E} (h : Has f δ) {r : W Gal(E/K) f.rank →* UnitaryMatrixGroup₂ m} {Y : RealIsobaricSum K} {γ : Sys K} {s : ℂ} {w : Pl E} {a a' : Multiset ℂ}

theorem tr1 (t : Two c s r) {A : Gal(E/K) → Multiset ℂ} {j e : ℕ} {G} (hG : (dat K h).Cls w (fun _ => A) j G) (e1 : G.right = 1) (n1 : placeAbsNorm₂ (w.under (𝓞 K)) ^ j = placeAbsNorm₂ w ^ e)
    (n2 : placeAbsNorm₂ (below (c : E →+* E) w) = placeAbsNorm₂ w) : (r G).val.trace = FunctorialLifts₂.ps e (A 1) * FunctorialLifts₂.ps e (A c) := by
  rw [(t G).1 e1, hG.2 () 1 1 e (by simp [e1]) (by rw [mul_one, n1]; exact congrArg (placeAbsNorm₂ · ^ e) (below_one w).symm),
    hG.2 () c 1 e (by simp [e1]) (by rw [mul_one, n1, ← n2])]
theorem trc (cc : c * c = 1) (t : Two c s r) {A : Gal(E/K) → Multiset ℂ} {j e : ℕ} {G} (hG : (dat K h).Cls w (fun _ => A) j G) (e1 : G.right = c)
    (n1 : placeAbsNorm₂ (w.under (𝓞 K)) ^ (j * 2) = placeAbsNorm₂ w ^ e) : (r G).val.trace = s * FunctorialLifts₂.ps e (A 1) := by
  rw [(t G).2 e1, hG.2 () 1 2 e (by simp [e1, pow_two, cc]) (by rw [n1]; exact congrArg (placeAbsNorm₂ · ^ e) (below_one w).symm)]

variable [IsGalois K E] (hc : c ≠ 1) (all : ∀ σ : Gal(E/K), σ = 1 ∨ σ = c) (t : Two c s r) (cl : (dat K h).Classes)
include hc all t cl

theorem split (un : Main.Unramified E) (sl : (dat K h).SatLift r Y) (ha : f.HasIsobaricSatakeParameters w a) {w' : Pl E} (ne : w' ≠ w) (u : w'.under (𝓞 K) = w.under (𝓞 K)) (ha' : f.HasIsobaricSatakeParameters w' a') :
    Y.HasIsobaricSatakeParameters (w.under (𝓞 K)) (ten a a') := by
  have ga := separating_hecke_characters_galois_statement K E
  obtain ⟨σ, hσ⟩ := ga.trans w w' u.symm
  have f' := (ga.under σ w).2.1
  rw [hσ] at f'
  have b : below (c : E →+* E) w = w' := by
    obtain rfl | rfl := all σ
    · exact absurd (hσ.symm.trans (ga.one w)) ne
    · rw [below_gal, inv_eq_of_mul_eq_one_right (sq hc all), hσ]
  have no : ∀ n (τ : Gal(E/K)), 0 < n → IsFr w n τ → τ = 1 := fun n τ hn hτ => (all τ).resolve_right fun e => ne (b.symm.trans (below_fr hn (e ▸ hτ)))
  obtain ⟨φ, hφ⟩ := (s_fr K E).ex w
  rw [no _ _ (zero_lt_placeNorm _) hφ, ← pow_one (Ideal.absNorm _)] at hφ
  have f1 := Nat.dvd_one.1 (dvd_of_one hφ)
  have n1 : placeAbsNorm₂ w = placeAbsNorm₂ (w.under (𝓞 K)) := by rw [(placeNorm_eq_pow_inertiaDeg (K := K) w).2, f1, pow_one]
  have n2 : placeAbsNorm₂ w' = placeAbsNorm₂ w := by rw [(placeNorm_eq_pow_inertiaDeg (K := K) w').2, u, n1, show w'.asIdeal.inertiaDeg (𝓞 K) = 1 from f'.trans f1, pow_one]
  obtain ⟨A, A1, Ac⟩ : ∃ A : Gal(E/K) → Multiset ℂ, A 1 = a ∧ A c = a' := ⟨fun x => if x = 1 then a else a', ite_eq_left rfl, ite_eq_right hc⟩
  have gd : (dat K h).Good w fun _ => A := fun _ x => by
    show f.HasIsobaricSatakeParameters (below (x : E →+* E) w) (A x)
    obtain rfl | rfl := all x
    · rwa [below_one, A1]
    · rwa [b, Ac]
  obtain ⟨G, hG, e⟩ := cl.ex w _ 1 1 gd hφ
  refine (sl w _ G gd hG _).2 ⟨roots_eq _ (by simp [ten, sat_ne un ha, sat_ne un ha', and_or_left, exists_or]) fun j _ => ?_,
    fun τ hτ => by rw [no _ _ one_pos hτ, map_one, map_one]⟩
  have hH := cl.pow w _ 1 G j hG
  rw [← map_pow, tr1 h t hH (no _ _ (pow_pos (zero_lt_placeNorm _) _) hH.1) (e := j) (by rw [one_mul, n1]) (by rw [b, n2]), A1, Ac, ten, FunctorialLifts₂.powerSum_tensor₅]

omit hc t cl [IsGalois K E] in
theorem good (ha : f.HasIsobaricSatakeParameters w a) (b : below (c : E →+* E) w = w) : (dat K h).Good w fun _ (_ : Gal(E/K)) => a := fun _ x => by
  show f.HasIsobaricSatakeParameters (below (x : E →+* E) w) _
  obtain rfl | rfl := all x
  · rwa [below_one]
  · rwa [b]

theorem inert (un : Main.Unramified E) (hs : s = 1 ∨ s = -1) (sl : (dat K h).SatLift r Y) (ha : f.HasIsobaricSatakeParameters w a) (f2 : w.asIdeal.inertiaDeg (𝓞 K) = 2) :
    Y.HasIsobaricSatakeParameters (w.under (𝓞 K)) (a.map (s * ·) + (pairs a).bind (Polynomial.nthRoots 2)) := by
  have fr := s_fr K E
  obtain ⟨φ, hφ⟩ := fr.ex w
  rw [← pow_one (Ideal.absNorm _)] at hφ
  have ev : ∀ j, IsFr w (placeAbsNorm₂ (w.under (𝓞 K)) ^ j) (1 : Gal(E/K)) → 2 ∣ j := fun j hj => f2 ▸ dvd_of_one hj
  rw [(all φ).resolve_left fun e => absurd (ev 1 (e ▸ hφ)) (by norm_num)] at hφ
  have od : ∀ j, IsFr w (placeAbsNorm₂ (w.under (𝓞 K)) ^ j) c → 2 ∣ j + 1 := fun j hj => ev _ (by
    rw [pow_add, ← sq hc all]; exact fr.mul w _ _ _ _ (pow_pos (zero_lt_placeNorm _) _) hj hφ)
  have b := below_fr (pow_pos (zero_lt_placeNorm _) _) hφ
  have n1 := (placeNorm_eq_pow_inertiaDeg (K := K) w).2
  rw [f2] at n1
  have gd := good h all ha b
  have a0 := sat_ne un ha
  have s0 : s ≠ 0 := by obtain rfl | rfl := hs <;> simp
  obtain ⟨G, hG, e⟩ := cl.ex w _ 1 c gd hφ
  refine (sl w _ G gd hG _).2 ⟨roots_eq _ ?_ fun j hj => ?_, fun τ hτ => ?_⟩
  · simpa [s0, a0] using pairs_ne a0
  · have hH := cl.pow w _ 1 G j hG
    rw [one_mul] at hH
    rw [← map_pow, FunctorialLifts₂.ps_add, ps_mul, ps_roots j hj]
    obtain e | e := all (G ^ j).right
    · obtain ⟨k, rfl⟩ := ev j (e ▸ hH.1)
      rw [tr1 h t hH e (e := k) (by rw [n1, pow_mul]) (by rw [b]), ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ two_pos, ps_pairs, pow_mul]
      obtain rfl | rfl := hs <;> ring
    · have o := od j (e ▸ hH.1)
      rw [trc h (sq hc all) t hH e (e := j) (by rw [n1, mul_comm, pow_mul]), ite_eq_right (by omega), add_zero]
      obtain rfl | rfl := hs
      · simp
      · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
  · rw [(all τ).resolve_right fun e => absurd (od 0 (by rwa [pow_zero, ← e])) (by norm_num), map_one, map_one]

theorem ram (un : Main.Unramified E) (hs : s = 1 ∨ s = -1) (fa : (dat K h).Factor r γ) (ha : f.HasIsobaricSatakeParameters w a) (e2 : w.asIdeal.ramificationIdx (𝓞 K) = 2) :
    lr γ (w.under (𝓞 K)) = pairs a + if s = 1 then a.map (· ^ 2) else 0 := by
  have fr := s_fr K E
  have i : IsFr w 1 c := by
    by_contra i
    have := ((separating_hecke_characters_galois_statement K E).frob w ((Subgroup.eq_bot_iff_forall _).2 fun σ hσ => (all σ).resolve_right fun e => i fun y => by rw [pow_one, ← e]; exact hσ y)).1
    exact absurd (e2.symm.trans this) (by norm_num)
  have b := below_fr one_pos i
  have o : IsFr w (placeAbsNorm₂ (w.under (𝓞 K))) (1 : Gal(E/K)) := by
    obtain ⟨φ, hφ⟩ := fr.ex w
    obtain rfl | rfl := all φ
    · exact hφ
    · simpa only [sq hc all, one_mul] using fr.mul w _ _ _ _ one_pos i hφ
  have n1 : placeAbsNorm₂ w = placeAbsNorm₂ (w.under (𝓞 K)) := by rw [(placeNorm_eq_pow_inertiaDeg (K := K) w).2, Nat.dvd_one.1 (dvd_of_one (by rwa [pow_one])), pow_one]
  have gd := good h all ha b
  have a0 := sat_ne un ha
  refine vandermonde_moment_uniqueness.2 _ _ ?_ fun j hj => ?_
  · split_ifs <;> simp [lr_ne, pairs_ne a0, a0]
  have A : ∀ σ : Gal(E/K), IsFr w (placeAbsNorm₂ (w.under (𝓞 K)) ^ j) σ := fun σ => by
    have := fr.pow w _ _ j (zero_lt_placeNorm _) o
    rw [one_pow] at this
    obtain rfl | rfl := all σ
    · exact this
    · simpa only [one_mul, mul_one] using fr.mul w _ _ _ _ one_pos i this
  choose G hG using fun σ => cl.ex w _ j σ gd (A σ)
  have F := fa w _ j {1, c} G gd hj (fun σ => iff_of_true (by simpa using all σ) (A σ)) fun σ _ => hG σ
  rw [Finset.sum_pair hc.symm, Finset.card_pair hc.symm, tr1 h t (hG 1).1 (hG 1).2 (e := j) (by rw [n1]) (by rw [b]),
    trc h (sq hc all) t (hG c).1 (hG c).2 (e := 2 * j) (by rw [n1, mul_comm])] at F
  show FunctorialLifts₂.ps j _ = FunctorialLifts₂.ps j _
  have P := ps_pairs j a
  rw [FunctorialLifts₂.ps_add]
  push_cast at F
  obtain rfl | rfl := hs
  · rw [ite_eq_left rfl, ps_sq]; linear_combination (F - P) / 2
  · rw [ite_eq_right (by norm_num), show FunctorialLifts₂.ps j 0 = 0 from rfl]; linear_combination (F - P) / 2

omit hc all cl [IsGalois K E] in
theorem inf (e : (dat K h).Infty r γ) (l l') (hl : HasIsobaricInfinitesimalCharacter₂ δ l) (hl' : HasIsobaricInfinitesimalCharacter₂ γ l') (τ : E →+* ℂ) :
    l' (τ.comp (algebraMap K E)) = (l τ).bind fun z => (l (τ.comp (c : E →+* E))).map (z + ·) := by
  refine s_ex.auxiliaryMapInjective (funext fun ζ => ?_)
  obtain ⟨U, hU, e⟩ := e (fun _ => l) l' (fun _ => hl) hl' τ ζ
  rw [tx, ← e, ← trace_eq, (t (inl U)).1 rfl, cy_inl_eq_trace_pow, cy_inl_eq_trace_pow, pow_one, pow_one, trace_eq, trace_eq, hU () 1, hU () c]
  show tx (l τ) ζ * tx (l (τ.comp (c : E →+* E))) ζ = _
  simp [tx, Multiset.map_bind, Multiset.sum_bind, s_ex.add_l, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

omit cl [IsGalois K E] in
theorem val (G : W Gal(E/K) f.rank) {P : Prop} (hP : P ↔ G.right = 1) (F : Gal(E/K) → ℕ → ℂ) (hF : ∀ x k, G.right ^ k • x = x → cycleEntryTrace G () x k = F x k) :
    (r G).val.trace = if P then F 1 1 * F c 1 else s * F 1 2 := by
  obtain e | e := all G.right
  · rw [ite_eq_left (hP.2 e), (t G).1 e, hF 1 1 (by simp [e]), hF c 1 (by simp [e])]
  · rw [ite_eq_right fun p => hc (e.symm.trans (hP.1 p)), (t G).2 e, hF 1 2 (by simp [e, pow_two, sq hc all])]

omit cl [IsGalois K E] in
theorem loc {R : Family} (e : (dat K h).Exact R r γ) (p : Nat.Primes) (u : E →+* PadicAlgCl p) (g : LG p) (hg : g ∈ CompletionLanglandsSubgroup (u.comp (algebraMap K E))) :
    R (u.comp (algebraMap K E)) γ g = if g ∈ CompletionLanglandsSubgroup u then R u δ g * R (u.comp (c : E →+* E)) δ g else s * R u δ (g ^ 2) := by
  obtain ⟨⟨l, hl⟩, e⟩ := e p u
  have v := hl ⟨g, hg⟩
  refine (e g _ v).trans ((val hc all t _ (P := g ∈ CompletionLanglandsSubgroup u) ?_ (fun x k => R (u.comp (x : E →+* E)) δ (g ^ k)) (v.2 ())).trans (by simp only [pow_one]; rfl))
  simp only [CompletionLanglandsSubgroup, Subgroup.mem_comap, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff, AlgEquiv.ext_iff]
  exact forall_congr' fun y => (Eq.congr_left (v.1 y).symm).trans u.injective.eq_iff
end AsaiLift

theorem AsaiLift.pack (tn : Ten) (un : ∀ (k : Type) [Field k] [NumberField k], Main.Unramified k) (R : Family) (fu : Functorial R)
    (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (c : Gal(E/K)) (d : Module.finrank K E = 2) (hc : c ≠ 1)
    {f : RealIsobaricSum E} {δ : Sys E} {s : ℂ} (h : Has f δ) (hs : s = 1 ∨ s = -1) : ∃ (m : ℕ) (r : AsaiLift.W Gal(E/K) f.rank →* UnitaryMatrixGroup₂ m) (Y : RealIsobaricSum K) (γ : Sys K),
      IsContinuousOnDual r ∧ AsaiLift.Two c s r ∧ (AsaiLift.dat K h).SatLift r Y ∧ IsAsai R c s f δ Y γ := by
  obtain ⟨_, cd, all⟩ := AsaiLift.two d hc
  obtain ⟨r, co, t⟩ := AsaiLift.exists_two tn hc all f.rank hs
  obtain ⟨cl, li⟩ := fu K E (AsaiLift.dat K h)
  obtain ⟨Y, γ, hY, rk, sl, fa, i, e⟩ := li _ r co
  exact ⟨_, r, Y, γ, co, t, sl, hY, by rw [rk, cd], fun w a ha => ⟨fun _ _ ne u ha' => AsaiLift.split h hc all t cl (un E) sl ha ne u ha',
    AsaiLift.inert h hc all t cl (un E) hs sl ha, AsaiLift.ram h hc all t cl (un E) hs fa ha⟩, AsaiLift.inf h t i, AsaiLift.loc h hc all t e⟩

theorem s_asai : St_asai := fun tn un R fu K E _ _ _ _ _ c d hc _ _ _ h hs =>
  have ⟨_, _, Y, γ, _, _, _, t⟩ := AsaiLift.pack tn un R fu K E c d hc h hs
  ⟨Y, γ, t⟩

end GeneralLinearForms.Twisted
