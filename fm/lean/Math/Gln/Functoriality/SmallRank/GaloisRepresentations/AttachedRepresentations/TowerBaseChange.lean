import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace ka
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

lemma rank_eq (gl : BaseChangeAndInduction.Glob) {K K' : Fld} [NumberField K] [NumberField K'] (hK : K ≤ K') {π : Cusp K (Fin n)}
    (hn : 0 < n) (b : AutomorphicTensorProduct.CF K') (w : AutomorphicTensorProduct.WBC hK {AutomorphicTensorProduct.cf π hn} {b}) : b.rk = n := by
  have ev := w.and ((BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae b.f).and (BaseChangeAndInduction.eventually_placeUnder (h := hK) (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)))
  obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance ev
  obtain ⟨P, m, o, -⟩ := cheb K' K' inferInstance ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
    1 (one_mem _) (B.filter Nat.Prime) (by simp)
  obtain ⟨e1, s1, s2⟩ := hB P m (fun p a b => o p (by simp [a, b])) m
  have := congrArg Multiset.card e1
  simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind, Multiset.card_map] at this
  exact (card_sat gl b.f b.2 _ s1).symm.trans (this.trans (card_sat gl π hn _ s2))

theorem exists_unitary_baseChange_of_irreducible₂ (gl : BaseChangeAndInduction.Glob) (hB : BaseChangeAndInduction.BCw) (hD : BaseChangeAndInduction.Desc) {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K']
    (st : Step d K K') {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} (hn : 0 < n)
    (u : π.Unitary) (h : IsAttachedIntegerExponent π ι e R) (irr : Irr (Gal K') (gen R)) :
    ∃ π' : Cusp K' (Fin n), π'.Unitary ∧ IsWeakBaseChangeOf π π' := by
  obtain ⟨⟨⟨i1, c1⟩, ⟨i2, c2⟩⟩, s, σ, η, C⟩ := PolarisedDeformation.step_cyc st
  have hd : d.Prime := st.2.2.1
  have ua : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf π hn} := by simpa [AutomorphicTensorProduct.Unit] using u
  obtain ⟨A', uA, wA, -⟩ := hB K K' d s σ η C hd c1 c2 {AutomorphicTensorProduct.cf π hn} ua
  have F := (hD K K' d s σ η C hd c1 c2).1 (AutomorphicTensorProduct.cf π hn) A' ua uA wA
  by_cases ht : AutomorphicTensorProduct.twI η {AutomorphicTensorProduct.cf π hn} = {AutomorphicTensorProduct.cf π hn}
  · exfalso
    have ht' : π.tw η = π := eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 ht))).2
    obtain ⟨ξ, hξ, hs⟩ := C.hom
    obtain ⟨χ, hχ, a⟩ := C.eta
    have : Fact d.Prime := ⟨hd⟩
    have s1 : s ∉ Gal K' := fun m => by
      have := (hξ ⟨s, C.mem⟩).2 m
      rw [hs] at this
      exact one_ne_zero (ofAdd_eq_one.1 this)
    exact no_twist hn h.1 C.le irr C.mem s1 (tr_zero gl inferInstance hn h hχ a ht')
  · obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 (F.1 ht)
    have rk := rank_eq gl C.le hn b wA
    obtain ⟨⟨m, π'⟩, hm⟩ := b
    change m = n at rk
    subst rk
    exact ⟨π', uA _ (Multiset.mem_singleton_self _), C.le, hn, wA⟩
end ka

theorem K.baseChangeExists_of_descent (gl : BaseChangeAndInduction.Glob) (hB : BaseChangeAndInduction.BCw) (hD : BaseChangeAndInduction.Desc) : K.BaseChangeExistsAlongTower := by
  intro l n _ K K' _ _ ι π e R hn tw u h irr
  have le : ∀ {a b : Fld}, FieldTower₃ a b → a ≤ b := fun t => by
    induction t with
    | refl => exact le_rfl
    | tail _ st ih => exact ih.trans st.choose_spec.2.2.2.1
  have key : ∀ c, FieldTower₃ K c → Gal K' ≤ Gal c →
      ∃ (_ : NumberField c) (π₂ : Cusp c (Fin n)), π₂.Unitary ∧ IsAttachedIntegerExponent π₂ ι e R := by
    intro c t
    induction t with
    | refl => exact fun _ => ⟨inferInstance, π, u, h⟩
    | @tail b c _ st ih =>
      intro hc
      obtain ⟨d, st⟩ := st
      have hbc : b ≤ c := st.2.2.2.1
      obtain ⟨i, π₂, u₂, h₂⟩ := ih (hc.trans (Gal_anti hbc))
      have : FiniteDimensional ℚ c := st.2.1.1.fd
      have : NumberField c := NumberField.mk
      obtain ⟨π₃, u₃, b₃⟩ := ka.exists_unitary_baseChange_of_irreducible₂ gl hB hD st hn u₂ h₂ (irr.mono hc)
      exact ⟨inferInstance, π₃, u₃, (ka.baseChange_iff_isAttachedIntegerExponent hn h₂ π₃ hbc).1 b₃⟩
  obtain ⟨_i, π', u', h'⟩ := key K' tw le_rfl
  exact ⟨π', u', (ka.baseChange_iff_isAttachedIntegerExponent hn h π' (le tw)).2 h'⟩

end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace kc
variable {n : ℕ}

theorem pow_card_of_stable {S : Multiset ℂ} {ζ : ℂ} (h0 : ∀ a ∈ S, a ≠ 0) (h : S = S.map (· * ζ)) :
    ζ ^ Multiset.card S = 1 := by
  have p0 : S.prod ≠ 0 := fun e => h0 0 (Multiset.prod_eq_zero_iff.1 e) rfl
  have := congrArg Multiset.prod h
  rw [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate] at this
  exact (mul_eq_left₀ p0).1 this.symm

theorem no_fix (gl : BaseChangeAndInduction.Glob) {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] {s : G} {σ : K' ≃+* K'}
    {η : AutomorphicRepresentationsGL.Hecke K} (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) (hd : d.Prime) {π : Cusp K (Fin n)} (hn : 0 < n)
    (cp : n.Coprime d) : π.tw η ≠ π := by
  intro ht
  haveI : Fact d.Prime := ⟨hd⟩
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  obtain ⟨χ, hχ, a⟩ := C.eta
  have s1 : s ∉ Gal K' := fun m => by
    have := (hξ ⟨s, C.mem⟩).2 m
    rw [hs] at this
    exact one_ne_zero (ofAdd_eq_one.1 this)
  have gal : GalOver K K' := ⟨C.le, fun g hg h hh => by
    have hK : h ∈ Gal K := Gal_anti C.le hh
    have m : g * h * g⁻¹ ∈ Gal K := mul_mem (mul_mem hg hK) (inv_mem hg)
    refine (hξ ⟨_, m⟩).1 ?_
    have e : (⟨g * h * g⁻¹, m⟩ : Gal K) = ⟨g, hg⟩ * ⟨h, hK⟩ * ⟨g, hg⟩⁻¹ := rfl
    rw [e, map_mul, map_mul, (hξ ⟨h, hK⟩).2 hh, mul_one, map_inv, mul_inv_cancel]⟩
  obtain ⟨B, hB⟩ := ka.sph_AE π
  obtain ⟨P, m, o, un, φ, hφ, hs'⟩ := ka.cheb K K' inferInstance gal s C.mem (B.filter Nat.Prime) (by simp)
  have hφK : φ ∉ Gal K' := fun h => s1 (by simpa using mul_mem h hs')
  have sp : (π.loc (pt K P m).v).Sph := (hB P m fun p a b => o p (by simp [a, b])).2
  have ef := ka.eta_frob inferInstance hχ a m un hφ
  have st := BaseChangeAndInduction.SupportCharacterSeparation.sat_tw gl π hn η sp (by rw [ht]; exact sp)
  rw [ht] at st
  have st := st.trans (congrArg (fun c : ℂˣ => Multiset.map (fun x => x * (c : ℂ)) (AutomorphicTensorProduct.sat (π.loc (pt K P m).v))) ef)
  have z1 := pow_card_of_stable (BaseChangeAndInduction.SupportCharacterSeparation.sat_ne gl π hn sp) st
  rw [ka.card_sat gl π hn _ sp] at z1
  have z2 : (χ ⟨φ, hφ.1⟩) ^ d = 1 := by
    have e : ξ (⟨φ, hφ.1⟩ ^ d) = 1 := by
      rw [map_pow]
      show Multiplicative.ofAdd (d • Multiplicative.toAdd (ξ ⟨φ, hφ.1⟩)) = 1
      simp
    rw [← map_pow]
    exact (hχ _).2 ((hξ _).1 e)
  have z3 : (χ ⟨φ, hφ.1⟩)⁻¹ ^ n = 1 := Units.ext (by simpa using z1)
  have z4 : (χ ⟨φ, hφ.1⟩)⁻¹ ^ d = 1 := by rw [inv_pow, z2, inv_one]
  have z5 := pow_gcd_eq_one.2 ⟨z3, z4⟩
  rw [show Nat.gcd n d = 1 from cp, pow_one] at z5
  exact hφK ((hχ ⟨φ, hφ.1⟩).1 (inv_eq_one.1 z5))
end kc

theorem hi.bcCop (gl : BaseChangeAndInduction.Glob) (hB : BaseChangeAndInduction.BCw) (hD : BaseChangeAndInduction.Desc) : hi.CoprimeCyclicCuspidalBaseChange := by
  intro n d K K' _ _ π hn st cp u
  obtain ⟨⟨⟨i1, c1⟩, ⟨i2, c2⟩⟩, s, σ, η, C⟩ := PolarisedDeformation.step_cyc st
  have hd : d.Prime := st.2.2.1
  have ua : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf π hn} := by simpa [AutomorphicTensorProduct.Unit] using u
  obtain ⟨A', uA, wA, -⟩ := hB K K' d s σ η C hd c1 c2 {AutomorphicTensorProduct.cf π hn} ua
  have F := (hD K K' d s σ η C hd c1 c2).1 (AutomorphicTensorProduct.cf π hn) A' ua uA wA
  by_cases ht : AutomorphicTensorProduct.twI η {AutomorphicTensorProduct.cf π hn} = {AutomorphicTensorProduct.cf π hn}
  · exact absurd (eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 ht))).2)
      (kc.no_fix gl C hd hn cp)
  · obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 (F.1 ht)
    have rk := ka.rank_eq gl C.le hn b wA
    obtain ⟨⟨m, π'⟩, hm⟩ := b
    change m = n at rk
    subst rk
    exact ⟨π', uA _ (Multiset.mem_singleton_self _), C.le, hn, wA⟩
end PolarisedDeformation
end
end
