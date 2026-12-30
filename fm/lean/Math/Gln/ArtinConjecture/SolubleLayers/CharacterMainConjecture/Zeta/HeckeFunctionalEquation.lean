import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Tate
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Avatar

namespace ArtinSoluble.C
open Z Zeta Zeta.FunctionalEquation₂ NumberField
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {G : Subgroup GQ} {S I : Set QPlace}

theorem Typ.Good.val_functional_equation (h : t.Good) (hG : IsOpen (G : Set GQ)) (le : G ≤ t.k) (hS : IsLev p G S) (hI : IsFinitePlaceSet G I) (sub : I ⊆ S)
    {k : GQ → ℤ} (crit : t.Crit k) : ∃ c ∈ WittSubring p, ‖c‖ = 1 ∧ ∃ y ∈ G, ∀ χ, Z.IsChar G S χ → IsAlg B G χ k →
      t.val G S I χ = c * χ y * t.bar.val G S (S \ I) (cyc p / χ) := by
  classical
  obtain ⟨F, _, rfl⟩ := exists_field hG
  have := h.isTotallyComplex F le
  obtain ⟨n, σ, -, en⟩ := h.exists_enum le hG
  obtain ⟨S', eS⟩ := (finite_place_image F hS.finite).exists_finset_coe
  obtain ⟨I', eI⟩ := (finite_place_image F hI.finite).exists_finset_coe
  let R := S' ∪ (Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))).toFinset
  have unr {χ η} (c : Z.IsChar (grp F) S χ) (av : IsPadicAvatar₂ B.ι η χ) : ∀ v ∉ S', WeilDeligneTheory.cond _ (lo η v) = 0 := (place_surjective_of_field F).forall.2 fun v n =>
    have n : v ∉ S := fun m => n (eS.ge ⟨v, m, rfl⟩)
    (ClassFieldsTheory.H.cond_zero (lo_cont η _)).2 ((TateFactors.unr_iff η _).1 ((av.unr_iff (mt (hS.above v) n)).2 (c.unr v n)))
  have m1 : ∀ v ∈ R \ S', (fun η => ep η v 0) ∈ mono B S k F := (place_surjective_of_field F).forall.2 fun v m => by
    have n := (Finset.mem_sdiff.1 m).2
    have hv : v.char ≠ p := fun e => n (eS.ge ⟨v, hS.above v e, rfl⟩)
    obtain ⟨γ, hγ⟩ := epsilonFactor_of_unramified (WeilDeligneTheory.ptV F (pl F v))
    obtain ⟨w, hw⟩ := PadicHeckeCharacter.recip_surj (K := F) (v := v) γ
    refine ⟨_, UnramifiedUnits.inv (UnramifiedUnits.vol (x := WeilDeligneTheory.ptV F (pl F v)) B.ι (not_dvd F hv) B.odd), w, PadicHeckeCharacter.mem_grp w, fun χ η c _ av => ?_⟩
    rw [av.loc v hv, hw, ← map_inv₀, ← map_mul]
    exact congrArg _ (hγ _ (lo_cont η _) (unr c av _ n)).1
  obtain ⟨c, hc, y, hy, e⟩ := MulMemClass.mul_mem (prod_mem m1) (prod_mem (t := S' \ I') fun v _ => sign_mem v)
  have cr (i) : 1 ≤ k (σ i) ∧ k (Qb.conj * σ i) ≤ 0 :=
    ⟨(crit _).2 (en.mem i), not_lt.1 fun c => (h.conj_mem _).1 ((crit _).1 c) (en.mem i)⟩
  choose u u4 hu using fun i => per_one B.ι (h.Ω_ne (σ i)) (cr i).1 (cr i).2
  have W := MulMemClass.mul_mem (prod_mem (t := .univ) fun i _ => UnramifiedUnits.root (mt (Nat.prime_eq_prime_of_dvd_pow (m := 2) Fact.out Nat.prime_two) B.odd) (u4 i)) hc
  refine ⟨_, W.1, W.2.2, y, hy, fun χ hχ a => ?_⟩
  obtain ⟨η, κ, av, al, hκ⟩ := TateFactors.exists_hecke a
  obtain ⟨η', av', d⟩ := exists_dual av
  have a' : IsAlg B (grp F) (cyc p / χ) (1 - k) := by
    simpa [div_eq_mul_inv, sub_eq_add_neg] using (isAlg_cyc.res le_top hG).mul (a.zpow (-1))
  obtain ⟨x, g⟩ := TateFactors.exists_gen h a crit av
  obtain ⟨x', g'⟩ := TateFactors.exists_gen h.bar a' (fun g => Iff.trans (by simp; omega) (crit g).not) av'
  have fe := bracket_functional_equation g g' d al (τ := emb F ∘ σ) (h.bijective F le en) (by simpa only [Function.comp, TateFactors.conj_emb, hκ]) (R := R) (S := S') (T := I')
    (fun v n => ((epsilonFactor_of_unramified _).choose_spec _ (lo_cont η v) (unr hχ av v fun m => n (Finset.mem_union_left _ m))).2
      fun m => n (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 m)))
    (by rw [← Finset.coe_subset, eS, eI]; exact Set.image_mono sub) Finset.subset_union_left
  have e := e χ η hχ a av
  simp only [Pi.mul_apply, Finset.prod_apply] at e
  simp only [Function.comp, TateFactors.conj_emb, hκ] at fe
  have cc (g : GQ) : Qb.conj * (Qb.conj * g) = g := by ext1 x; exact Qb.toC.injective (by simp [Qb.toComplex_conj])
  have per : TateFactors.per t (grp F) k * B.ι (∏ i, gInf (k (σ i)) (k (Qb.conj * σ i))) = (∏ i, u i) * TateFactors.per t.bar (grp F) (1 - k) := by
    rw [per_eq h le en, per_eq h.bar le (σ := fun i => Qb.conj * σ i) ⟨fun i m => (h.conj_mem _).1 m (en.mem i), fun g m => by
      simpa only [mul_inv_rev, mul_assoc, inv_mul_eq_of_eq_mul (cc g).symm] using en.bij _ ((h.conj_mem g).2 m)⟩]
    simp only [wt_out a, map_prod, ← Finset.prod_mul_distrib, hu, Typ.bar, cc, Pi.sub_apply, Pi.one_apply]
  rw [TateFactors.val_eq a av, TateFactors.val_eq a' av', image_diff hI, ← eS, ← eI, ← Finset.coe_sdiff, fe, map_mul, map_mul, e, ← mul_assoc, ← mul_assoc, per]
  ring

open Classical in
theorem Typ.Good.val_tame (h : t.Good) (hG : IsOpen (G : Set GQ)) {v : QPlace} (hv : v.char ≠ p) :
    ∃ (γ : GQ →₀ WittSubring p) (c : WittSubring p) (y : GQ), ↑γ.support ⊆ (v.D ⊓ G : Set GQ) ∧ y ∈ v.D ⊓ G ∧ ‖γ.sum fun _ a => (a : ℂ_[p])‖ = 1 ∧
      ∀ S I χ k, IsLev p G S → I ⊆ S → v ∉ S → Z.IsChar G (S ∪ primeOf G v) χ → IsAlg B G χ k → t.Crit k →
        (∀ g ∈ v.I ⊓ G, ‖χ g - 1‖ < 1) →
        t.val G (S ∪ primeOf G v) (I ∪ primeOf G v) χ = (γ.sum fun g a => a * χ g) * t.val G (S ∪ primeOf G v) I χ +
          if Z.IsChar G S χ then (v.char ^ Z.resDeg G v - 1) * c * χ y * t.val G S I χ else 0 := by
  obtain ⟨F, _, rfl⟩ := exists_field hG
  have nd := not_dvd F hv
  obtain ⟨Q, _, u, ζ, n, hζ, gauss⟩ := exists_gauss (WeilDeligneTheory.ptV F (pl F v))
  obtain ⟨δ, mass, key⟩ := tame_num (WeilDeligneTheory.ptV F (pl F v))
  have W := MulMemClass.mul_mem (UnramifiedUnits.vol (x := WeilDeligneTheory.ptV F (pl F v)) B.ι nd B.odd) (UnramifiedUnits.inv (UnramifiedUnits.nat (n := (WeilDeligneTheory.ptV F (pl F v)).v.asIdeal.absNorm) nd))
  rw [← map_natCast B.ι, ← div_eq_mul_inv, ← map_div₀] at W
  generalize ((TateFactors.dx (WeilDeligneTheory.ptV F (pl F v))).real _ / _ : ℂ) = c at gauss mass key W
  have lift (u : (WeilDeligneTheory.ptV F (pl F v)).Kˣ) : ∃ y ∈ v.D ⊓ grp F, ∀ η χ, IsPadicAvatar₂ B.ι η χ → χ y = B.ι (lo η (pl F v) u) := by
    obtain ⟨w, rfl⟩ := PadicHeckeCharacter.recip_surj (K := F) (v := v) u
    exact ⟨w, mem_D w, fun _ _ av => av.loc v hv w⟩
  choose y y1 y2 using lift
  let a (i) : WittSubring p := ⟨B.ι c * B.ι (ζ i), MulMemClass.mul_mem W.1 (UnramifiedUnits.root (mt (Fact.out : p.Prime).dvd_of_dvd_pow nd)
    ((map_pow B.ι _ _).symm.trans ((congrArg B.ι (hζ i)).trans B.ι.map_one))).1⟩
  have sum (χ : GQ → ℂ_[p]) : ((∑ i, Finsupp.single (y (u i)) (a i)).sum fun g a => a * χ g) = ∑ i, B.ι c * B.ι (ζ i) * χ (y (u i)) := by
    rw [← Finsupp.sum_finset_sum_index (by simp) (by simp [add_mul])]
    exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index (by simp)
  refine ⟨∑ i, .single (y (u i)) (a i), ⟨_, W.1⟩, y δ, (Finsupp.mem_supported ℕ _).1 (sum_mem fun i _ => Finsupp.single_mem_supported ℕ _ (y1 _)),
    y1 _, ?_, fun S I χ k hS hI n hχ al crit pro => ?_⟩
  · have := congrArg B.ι ((gauss 1 fun _ _ _ => rfl).symm.trans mass)
    have s := sum fun _ => 1
    simp only [MonoidHom.one_apply, Units.val_one, mul_one, map_sum, map_mul, map_neg] at this s
    rw [s, this, norm_neg, W.2.2]
  obtain ⟨η, -, av, -⟩ := TateFactors.exists_hecke al
  obtain ⟨x, g⟩ := TateFactors.exists_gen h al crit av
  have tr := tame (x := WeilDeligneTheory.ptV F (pl F v)) B.ι nd (lo_cont η _) <| (PadicHeckeCharacter.recip_surj (K := F) (v := v)).forall.2 fun w e => by
    have d := TateFactors.norm_eq (pl F v) (PadicHeckeCharacter.recip F v w)
    rw [show WeilDeligneTheory.F.od (PadicHeckeCharacter.recip F v w) = 0 from congrArg (-WithZero.log ·) e, neg_zero, zpow_zero, PadicHeckeCharacter.norm_recip,
      zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (by exact_mod_cast (Form.FC.one_lt_q _).ne')] at d
    have := pro w ((WeilDeligneTheory.weil.ker _ _ w.2).1.1 d)
    rwa [av.loc v hv w] at this
  have iff : WeilDeligneTheory.cond _ (lo η (pl F v)) = 0 ↔ Z.IsChar (grp F) S χ := by
    refine ((ClassFieldsTheory.H.cond_zero (lo_cont η _)).trans (TateFactors.unr_iff η _).symm).trans ⟨fun u => { hχ with unr := fun w m => ?_ }, fun c => (av.unr_iff hv).2 (c.unr v n)⟩
    by_cases e : w ∈ primeOf (grp F) v
    exacts [(av.unr_iff (mt (hS.above w) m)).1 ((place_eq_iff_exists_smul F).2 e ▸ u), hχ.unr w (not_or.2 ⟨m, e⟩)]
  have key : FunctionalEquation₂.num η (pl F v) 0 = _ * TateFactors.eu η (pl F v) 0 + _ := key (lo η _) (lo_cont η _) tr
  have n := mt (mem_image hS.toIsFinitePlaceSet).1 n
  simp only [TateFactors.val_eq al av, image_add, g.bracket_insert_eq_eulerFactor_mul (finite_place_image F hS.finite) (Set.image_mono hI) n,
    bracket_insert_insert g (finite_place_image F hS.finite) (Set.image_mono hI) n, sum, y2 _ _ _ av]
  rw [key, gauss _ tr, if_congr iff rfl rfl, show (WeilDeligneTheory.ptV F (pl F v)).v.asIdeal.absNorm = _ from absNorm_eq F v]
  split_ifs <;> simp only [map_mul, map_add, map_sum, map_sub, map_one, map_zero, Nat.cast_pow, map_pow, map_natCast] <;> ring

theorem Typ.Good.val_local (h : t.Good) (v : QPlace) {χ₀ : GQ → ℂ_[p]} {k : GQ → ℤ} (a : IsAlg B G χ₀ k) (crit : t.Crit k)
    (wt : k 1 + k Qb.conj = 1) : ∃ c : ℂ_[p], c ≠ 0 ∧ ∀ S I χ, IsLev p G S → IsFinitePlaceSet G I → I ⊆ S → v ∈ S \ I → Z.IsChar G S χ →
      IsAlg B G χ k → (∀ g ∈ v.D ⊓ G, χ g = χ₀ g) → t.val G S (I ∪ primeOf G v) χ = c * t.val G S I χ := by
  obtain ⟨F, _, rfl⟩ : ∃ (F : IntermediateField ℚ Qb) (_ : NumberField F), grp F = G := a.elim fun π e => ⟨π.K, inferInstance, e.1⟩
  obtain ⟨μ, κ, av₀, al, hκ⟩ := TateFactors.exists_hecke a
  obtain ⟨x, g⟩ := TateFactors.exists_gen h a crit av₀
  have hx := weight g al (τ := emb F 1) fun q => by
    have q : k (Qb.conj * 1) = k 1 := by rw [← hκ, ← hκ, ← TateFactors.conj_emb, q]
    simpa only [← crit _, q, iff_not_self] using h.conj_mem 1
  rw [TateFactors.conj_emb, hκ, hκ, mul_one, ← Int.cast_add, wt, Int.cast_one] at hx
  have e0 : TateFactors.eu μ (pl F v) 0 ≠ 0 := g.eulerFactor_ne_zero (by rw [Complex.zero_re]; linarith)
  refine ⟨B.ι (FunctionalEquation₂.num μ (pl F v) 0 / TateFactors.eu μ (pl F v) 0), (map_ne_zero _).2 (div_ne_zero (num_ne g (by linarith) _) e0),
    fun S I χ hS hI sub hv _ b eq => ?_⟩
  obtain ⟨η, -, av, -⟩ := TateFactors.exists_hecke b
  obtain ⟨_, g⟩ := TateFactors.exists_gen h b crit av
  obtain ⟨m, hm⟩ := avatar_eq_loc_mul B k F v
  have loc : η.loc (pl F v) = μ.loc (pl F v) := MonoidHom.ext <| PadicHeckeCharacter.recip_surj.forall.2 fun w => Units.ext <| B.ι.injective <|
    ((Group.isUnit _).map m).mul_right_cancel ((hm _ _ b av w).symm.trans ((eq _ (mem_D w)).trans (hm _ _ a av₀ w)))
  have le := Set.subset_diff_singleton (Set.image_mono sub) (mt (mem_image hI).1 hv.2)
  rw [TateFactors.val_eq b av, TateFactors.val_eq b av, image_add, ← Set.insert_diff_self_of_mem (Set.mem_image_of_mem (pl F) hv.1),
    bracket_insert_insert g (finite_place_image F hS.finite).diff le (·.2 rfl), g.bracket_insert_eq_eulerFactor_mul (finite_place_image F hS.finite).diff le (·.2 rfl), mul_left_comm, ← map_mul, ← mul_assoc,
    show TateFactors.eu η (pl F v) 0 = TateFactors.eu μ (pl F v) 0 by rw [TateFactors.eu, TateFactors.sa, loc]; rfl, div_mul_cancel₀ _ e0,
    show FunctionalEquation₂.num η (pl F v) 0 = FunctionalEquation₂.num μ (pl F v) 0 by rw [FunctionalEquation₂.num, TateFactors.sa, ep, lo, loc]; rfl]

end ArtinSoluble.C
