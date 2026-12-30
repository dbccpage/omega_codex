import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.NontrivialLocalCharacter

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data Polynomial
open scoped Classical

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem exists_prim (n : ℕ) (hn : 0 < n) : ∃ μ : Qb, IsPrimitiveRoot μ n := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root (cyclotomic n Qb) (by
    rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.mpr hn).ne')
  exact ⟨μ, (isRoot_cyclotomic_iff_charZero hn).mp hμ⟩

theorem global_odd {F' : Fld} (hfd : FiniteDimensional ℚ F') {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) :
    GlobalChar F' l := by
  set d := Module.finrank ℚ F' with hd
  have hd0 : 0 < d := Module.finrank_pos
  set n := l ^ (d + 1) with hn
  have hn0 : 0 < n := pow_pos hl.pos _
  have : NeZero n := ⟨hn0.ne'⟩
  have hn1 : 1 < n := Nat.one_lt_pow (Nat.succ_ne_zero d) hl.one_lt
  have : Fact (1 < n) := ⟨hn1⟩
  obtain ⟨μ, hμ⟩ := exists_prim n hn0
  let χQ : AbsGaloisRat →* (ZMod n)ˣ := hμ.autToPow ℚ
  have hspec : ∀ g : AbsGaloisRat, μ ^ ((χQ g : ZMod n).val) = g μ := fun g => hμ.autToPow_spec ℚ g
  have hinj : ∀ u v : (ZMod n)ˣ, μ ^ (u : ZMod n).val = μ ^ (v : ZMod n).val → u = v := by
    intro u v h
    exact Units.ext (ZMod.val_injective n (hμ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))
  have hsurj : Function.Surjective χQ := by
    intro u
    have hμ' : IsPrimitiveRoot (μ ^ (u : ZMod n).val) n := hμ.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
    have hmin : minpoly ℚ (μ ^ (u : ZMod n).val) = minpoly ℚ μ := by
      rw [← cyclotomic_eq_minpoly_rat hμ' hn0, ← cyclotomic_eq_minpoly_rat hμ hn0]
    obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) (E := Qb)).mp hmin
    refine ⟨g, hinj _ _ ?_⟩
    rw [hspec]
    exact hg
  set H := (Gal F').map χQ with hH
  have hfi : Module.finrank ℚ F' = (Gal F').index := IntermediateField.finrank_eq_fixingSubgroup_index Qb F'
  have hidx : H.index ∣ d := by
    rw [hd, hfi]
    exact Subgroup.index_map_dvd _ hsurj
  have hcard : Nat.card H * H.index = l ^ d * (l - 1) := by
    rw [Subgroup.card_mul_index, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, hn,
      Nat.totient_prime_pow_succ hl]
  have hldvd : l ∣ Nat.card H := by
    by_contra hnd
    have hcop : Nat.Coprime (Nat.card H) (l ^ d) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hl).mpr hnd)))
    have hdv : Nat.card H ∣ l - 1 := hcop.dvd_of_dvd_mul_left ⟨H.index, hcard.symm⟩
    have hle : Nat.card H ≤ l - 1 := Nat.le_of_dvd (by have := hl.two_le; omega) hdv
    have hidx_le : H.index ≤ d := Nat.le_of_dvd hd0 hidx
    have hlt : d < l ^ d := Nat.lt_pow_self hl.one_lt
    have hpos : 0 < l - 1 := by have := hl.two_le; omega
    have : l ^ d * (l - 1) ≤ H.index * (l - 1) := by
      rw [← hcard, mul_comm (Nat.card H)]
      exact Nat.mul_le_mul_left _ hle
    have := Nat.le_of_mul_le_mul_right this hpos
    omega
  have hcyc : IsCyclic (ZMod n)ˣ := ZMod.isCyclic_units_of_prime_pow l hl hl2 (d + 1)
  have hHc : IsCyclic H := Subgroup.isCyclic H
  have : Fact (1 < l) := ⟨hl.one_lt⟩
  let e := zmodCyclicMulEquiv hHc
  let ψH : H →* Multiplicative (ZMod l) :=
    (ZMod.castHom hldvd (ZMod l)).toAddMonoidHom.toMultiplicative.comp e.symm.toMonoidHom
  have hψ0 : ψH (e (Multiplicative.ofAdd 1)) ≠ 1 := by
    simp only [ψH, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    show Multiplicative.ofAdd ((ZMod.castHom hldvd (ZMod l)) 1) ≠ 1
    rw [map_one]
    exact fun h => one_ne_zero (Multiplicative.ofAdd.injective h)
  let θ : AbsGaloisRat → ZMod l := fun g =>
    if hg : g ∈ Gal F' then Multiplicative.toAdd (ψH ⟨χQ g, Subgroup.mem_map_of_mem _ hg⟩) else 0
  have hθ : ∀ g (hg : g ∈ Gal F'), θ g = Multiplicative.toAdd (ψH ⟨χQ g, Subgroup.mem_map_of_mem _ hg⟩) :=
    fun g hg => dif_pos hg
  refine ⟨θ, fun a ha b hb => ?_, ⟨IntermediateField.adjoin ℚ {μ}, ?_, fun a ha h hh => ?_⟩, ?_⟩
  · rw [hθ _ (mul_mem ha hb), hθ a ha, hθ b hb, ← toAdd_mul, ← map_mul]
    congr 2
    exact Subtype.ext (map_mul χQ a b)
  · exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral μ)
  · obtain ⟨hh1, hh2⟩ := Subgroup.mem_inf.mp hh
    have hfix : h μ = μ := mem_Gal.mp hh2 μ (IntermediateField.mem_adjoin_simple_self ℚ μ)
    have h1 : χQ h = 1 := by
      apply hinj
      rw [hspec, hfix, Units.val_one, ZMod.val_one n, pow_one]
    rw [hθ _ (mul_mem ha hh1), hθ a ha]
    congr 2
    apply Subtype.ext
    show χQ (a * h) = χQ a
    rw [map_mul, h1, mul_one]
  · obtain ⟨g, hg, hge⟩ := Subgroup.mem_map.mp (e (Multiplicative.ofAdd 1)).2
    refine ⟨g, hg, ?_⟩
    rw [hθ g hg]
    have : (⟨χQ g, Subgroup.mem_map_of_mem _ hg⟩ : H) = e (Multiplicative.ofAdd 1) := Subtype.ext hge
    rw [this]
    exact fun h => hψ0 (Multiplicative.toAdd.injective (by rw [h]; rfl))

theorem omega2 : ArtinGalois.BNodes5.Omega2 :=
  omega2_of_globalOdd fun _ _ _ hfd _ _ hl hl2 => global_odd hfd hl hl2

end ArtinGaloisProofs.b1_omega
