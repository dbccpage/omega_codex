import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.CentralCharactersOfFactor

open Subgroup
open scoped Classical Nat
noncomputable section
namespace GeneralLinearForms.Unique.Image
open FlatP

theorem fact_dvd {m l : ℕ} (p : l.Prime) (h : m < 2 * l) : ∃ r, ¬l ∣ r ∧ m ! ∣ l * r := by
  by_cases d : l ∣ (m !)
  · obtain ⟨r, e⟩ := d
    refine ⟨r, fun k => ?_, e ▸ dvd_rfl⟩
    have : l ^ 2 ∣ m ! := e ▸ sq l ▸ mul_dvd_mul_left l k
    rw [p.pow_dvd_factorial_iff (b := 2) (Nat.log_lt_of_lt_pow' two_ne_zero (h.trans_le (by rw [sq]; exact Nat.mul_le_mul_right l p.two_le)))] at this
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, pow_one, Nat.le_div_iff_mul_le p.pos] at this
    omega
  · exact ⟨_, d, dvd_mul_left _ _⟩

theorem s_sylow (h59 : St_real) : St_sylow := by
  intro G _ O k hi pm k0 kl lt
  have ct (y) (m : y ∈ closure (O : Set (CircleCharacters (DerivedGroupCentre G)))) : Continuous y :=
    closure_induction (fun x m => (pm x m).1) continuous_const (fun _ _ _ _ a b => a.mul b) (fun _ _ a => a.inv) m
  refine ⟨closed_A, inf_le_left, ct, fun s hs => ⟨_, le_rfl, hs, fun g y m => ?_, ?_⟩⟩
  · exact (closure_le ((closure (O : Set (CircleCharacters (DerivedGroupCentre G)))).comap (actHom g))).2 (fun x m => subset_closure ((pm x m).2 g)) m
  let _ : MulAction G O := { smul g χ := ⟨act g χ, (pm _ χ.2).2 g⟩, one_smul χ := Subtype.ext (act_one _), mul_smul g h χ := Subtype.ext (act_act g h _).symm }
  let U₀ := (MulAction.toPermHom G O).ker
  have mem (g) : g ∈ U₀ ↔ ∀ χ : O, ∀ a, act g χ.1 a = χ.1 a := Equiv.ext_iff.trans (forall_congr' fun χ => Subtype.ext_iff.trans DFunLike.ext_iff)
  have dv : U₀.relIndex ⊤ ∣ O.card ! := by
    rw [relIndex_top_right, index_ker, ← Fintype.card_coe, ← Fintype.card_perm, ← Nat.card_eq_fintype_card]
    exact card_subgroup_dvd_card _
  have op : IsOpen (U₀ : Set G) := isOpen_of_isClosed_of_finiteIndex _ (by
    have : (U₀ : Set G) = ⋂ χ : O, ⋂ a, {g | act g χ.1 a = χ.1 a} := Set.ext fun g => by simpa using mem g
    rw [this]
    exact isClosed_iInter fun χ => isClosed_iInter fun a => isClosed_eq ((pm _ χ.2).1.comp
      (((continuous_inv.mul continuous_const).mul continuous_inv.inv).subtype_mk _)) continuous_const)
  have nm (g) : Normalises g U₀ := fun p => ⟨fun h => by simpa [mul_assoc] using Normal.conj_mem' inferInstance _ h g, fun h => Normal.conj_mem inferInstance _ h g⟩
  have (l : Fin (k + 1)) : ∃ u, l.1.Prime → l.1 ∣ k → ¬l.1 ∣ (zpowers u ⊔ U₀).index := by
    by_cases h : l.1.Prime ∧ l.1 ∣ k
    · obtain ⟨r, n, d⟩ := fact_dvd h.1 (lt l h.1 h.2)
      obtain ⟨u, -, e⟩ := exists_cyclic le_top (fun g _ => nm g) h.1 (fun e : r = 0 => n (e ▸ dvd_zero _)) (dv.trans d)
      exact ⟨u, fun _ _ t => n (t.trans (relIndex_top_right (zpowers u ⊔ U₀) ▸ e))⟩
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose u hu using this
  obtain ⟨c, hc⟩ := Finset.gcd_eq_sum_mul Finset.univ fun l => ((zpowers (u l) ⊔ U₀).index : ℤ)
  obtain ⟨a, b, ab⟩ : IsCoprime (Finset.univ.gcd fun l => ((zpowers (u l) ⊔ U₀).index : ℤ)) k := Int.isCoprime_iff_gcd_eq_one.2 (Nat.coprime_of_dvd fun l p d e =>
    hu ⟨l, Nat.lt_succ_of_le (Nat.le_of_dvd k0 e)⟩ p e (Int.natCast_dvd_natCast.1 ((Int.natCast_dvd.2 d).trans (Finset.gcd_dvd (Finset.mem_univ _)))))
  refine ⟨_, fun l => zpowers (u l) ⊔ U₀, fun l y => y ^ (a * c l), fun l => ⟨U₀, u l, op, nm _, rfl, fun y m => ?_⟩, fun y m => ?_⟩
  · have m := zpow_mem m (a * c l)
    refine ⟨m, fun _ _ => mul_zpow _ _ _, fun g _ => (act_zpow _ _ _).symm, fun g t => ?_, fun H s _ f => h59 G H _ hi (isOpen_mono s op) (ct _ m) f⟩
    exact (closure_le ((actHom g).eqLocus (.id _))).2 (fun x m => MonoidHom.ext ((mem g).1 t ⟨x, m⟩)) m
  have yk : y ^ k = 1 := (closure_le (powMonoidHom k : CircleCharacters (DerivedGroupCentre G) →* _).ker).2 (fun x t => kl x t) m
  have key (l) : trc (zpowers (u l) ⊔ U₀) (fun y => y ^ (a * c l)) y = y ^ (a * ((zpowers (u l) ⊔ U₀).index * c l)) := by
    have := (zpowers (u l) ⊔ U₀).quotient_finite_of_isOpen (isOpen_mono le_sup_right op)
    have := Fintype.ofFinite (G ⧸ (zpowers (u l) ⊔ U₀))
    simp only [trc, act_zpow, act_act, mul_inv_cancel, act_one]
    rw [finprod_eq_prod_of_fintype, Finset.prod_const, Finset.card_univ, index, Nat.card_eq_fintype_card, ← zpow_natCast, ← zpow_mul, mul_assoc, mul_comm (c l)]
  simp only [key]
  have ps (f : Fin (k + 1) → ℤ) : ∏ l, y ^ f l = y ^ ∑ l, f l := (map_prod (zpowersHom _ y) (fun l => .ofAdd (f l)) _).symm
  rw [ps, ← Finset.mul_sum, ← hc, eq_sub_of_add_eq ab, zpow_sub, zpow_mul', zpow_natCast, yk]
  simp

end GeneralLinearForms.Unique.Image
