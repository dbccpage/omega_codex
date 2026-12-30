import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.FieldModel
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.AuxiliaryFields
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.GoodReduction
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open EllipticTateModule (IsOpenKernelHom ez um IsValuationRingOf SplC)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.NumberFieldModelTransfer
variable {l : ℕ} [Fact l.Prime]

theorem ai (g : G) (x : Qb) : g (g⁻¹ x) = x := g.apply_symm_apply x
theorem ia (g : G) (x : Qb) : g⁻¹ (g x) = x := g.symm_apply_apply x

def cj (g : G) (K : Fld) : Fld := K.map ((g⁻¹ : G) : Qb →ₐ[ℚ] Qb)

theorem mem_conjField_iff {g : G} {K : Fld} {x : Qb} : x ∈ cj g K ↔ g x ∈ K := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have : g ((g⁻¹ : G) z) = z := ai g z
    simpa [this] using hz
  · exact fun h => ⟨g x, h, ia g x⟩

theorem mem_gal_conjField_iff₂ {g h : G} {K : Fld} : h ∈ Gal (cj g K) ↔ g * h * g⁻¹ ∈ Gal K := by
  constructor
  · refine fun e => mem_Gal.2 fun x hx => ?_
    have e1 : h (g⁻¹ x) = g⁻¹ x := mem_Gal.1 e _ (mem_conjField_iff.2 (by rwa [ai]))
    show g (h (g⁻¹ x)) = x
    rw [e1, ai]
  · refine fun e => mem_Gal.2 fun x hx => ?_
    have e1 : g (h (g⁻¹ (g x))) = g x := mem_Gal.1 e _ (mem_conjField_iff.1 hx)
    rw [ia] at e1
    exact g.injective e1

theorem ez_map_mul (a b : G) : ez l (a * b) = ez l a * ez l b :=
  map_mul (cyclotomicCharacter Qb l) a.toRingEquiv b.toRingEquiv

theorem ez_one_eq_one : ez l (1 : G) = 1 := map_one (cyclotomicCharacter Qb l)

theorem residualCyclotomic_conj (g a : G) : eb l (g⁻¹ * a * g) = eb l a := by
  have : ez l (g⁻¹ * a * g) = ez l a := by
    rw [ez_map_mul, ez_map_mul, mul_comm (ez l g⁻¹), mul_assoc, ← ez_map_mul, inv_mul_cancel, ez_one_eq_one, mul_one]
  rw [eb, this, eb]

theorem hom_inv {r : Rep 2 (ZMod l)} {H : Subgroup G} (hr : IsHom H r) {g : G} (hg : g ∈ H) : r g⁻¹ = (r g)⁻¹ := by
  have h1 : r 1 = 1 := by
    have := hr 1 H.one_mem 1 H.one_mem
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  have := hr g hg g⁻¹ (H.inv_mem hg)
  rw [mul_inv_cancel, h1] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem peuRamifiee_smul {F K : Fld} {r : Rep 2 (ZMod l)} {P : Ideal Zb} (hP : P.IsMaximal) (hr : IsHom (Gal F) r) (hK : F ≤ K)
    {g : G} (hg : g ∈ Gal F) (h : Peu (cj g K) P r) : Peu K (g • P) r := by
  obtain ⟨X, ζ, y, hζ, hf, hi, hm⟩ := h
  have bk : ∀ a ∈ loc K (g • P), g⁻¹ * a * g ∈ loc (cj g K) P := fun a ha =>
    ⟨mem_Dec_smul.1 ha.1, mem_gal_conjField_iff₂.2 (by simpa [mul_assoc] using ha.2)⟩
  have ap : ∀ (a : G) z, a (g z) = g ((g⁻¹ * a * g) z) := fun a z => (ai g _).symm
  refine ⟨X * (r g)⁻¹, g ζ, g y, hζ.map_of_injective g.injective, fun a ha => ?_, fun O hO => ?_, fun a ha => ?_⟩
  · rw [← map_pow, ap, hf _ (bk a ha)]
  · obtain ⟨O₀, h0⟩ := EllipticTateModule.GoodReductionValuationRing.exO hP
    have := (EllipticTateModule.GoodReductionValuationRing.smul_mem_valuationSubring_iff hP h0 hO).2 (hi O₀ h0)
    simpa using this
  · obtain ⟨κ, e1, e2⟩ := hm _ (bk a ha)
    refine ⟨κ, ?_, ?_⟩
    · rw [ap, e1, map_mul, map_pow]
    · have ha' : a ∈ Gal F := Gal_anti hK ha.2
      have hb : g⁻¹ * a * g ∈ Gal F := mul_mem (mul_mem (inv_mem hg) ha') hg
      have e3 : r a = r g * r (g⁻¹ * a * g) * (r g)⁻¹ := by
        rw [← hom_inv hr hg, ← hr g hg _ hb, ← hr _ (mul_mem hg hb) _ (inv_mem hg)]
        congr 1
        group
      have e4 : X * (r g)⁻¹ * r a * (X * (r g)⁻¹)⁻¹ = X * r (g⁻¹ * a * g) * X⁻¹ := by
        rw [e3]; group
      rw [e4, e2, residualCyclotomic_conj]

theorem up_fin {α : Type} (S : Finset α) (N : α → Fld) (h : ∀ a ∈ S, FiniteDimensional ℚ (N a) ∧ UnramIn l (N a)) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ UnramIn l M ∧ ∀ a ∈ S, N a ≤ M := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⊥, inferInstance, fun P _ _ g _ => mem_Gal.2 fun x hx => ?_, by simp⟩
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact g.commutes q
  | insert a S _ ih =>
    obtain ⟨M, f, u, le⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    obtain ⟨fa, ua⟩ := h a (Finset.mem_insert_self a S)
    refine ⟨M ⊔ N a, IntermediateField.finiteDimensional_sup M (N a), unram_sup u ua, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact le_sup_right
    · exact (le b hb).trans le_sup_left
end TotallyRealModularity.NumberFieldModelTransfer
namespace TotallyRealModularity
open NumberFieldModelTransfer
theorem formTOf : FormTOf := NumberFieldModelTransfer.formT0
theorem mdlEx : NumberFieldModelExists := NumberFieldModelTransfer.numberFieldModelExists_holds
theorem potOf : UniformUnramifiedFieldImplication := by
  intro sh l _ F r l2 fF sp rs od
  have : NumberField F := { to_finiteDimensional := fF }
  have fin : {v : Pl F | v.asIdeal ∣ Ideal.span {(l : 𝓞 F)}}.Finite := Ideal.finite_factors (by
    simpa using (Fact.out : l.Prime).ne_zero)
  have ex : ∀ v : Pl F, ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 F) = v.asIdeal := WeilDeligneTheory.exists_over F
  choose R hR ho using ex
  have lR : ∀ v ∈ fin.toFinset, (l : Zb) ∈ R v := fun v hv => by
    have h1 : (l : 𝓞 F) ∈ (R v).under (𝓞 F) := by
      rw [ho, ← Ideal.dvd_span_singleton]; simpa using hv
    simpa using h1
  have sh' : ∀ v ∈ fin.toFinset, ∃ N : Fld, FiniteDimensional ℚ N ∧ UnramIn l N ∧ ∀ K : Fld, F ≤ K →
      FiniteDimensional ℚ K → Ine (R v) ≤ Gal K → loc K (R v) ≤ Gal N → Peu K (R v) r := fun v hv =>
    sh l F (R v) r l2 fF (hR v) (lR v hv) (sp _ (hR v) (lR v hv))
      ⟨fun a ha b hb => rs.fz.1 a ha.2 b hb.2, rs.fz.2.imp fun _ h => ⟨h.1, fun g hg => h.2 g ⟨hg.1.2, hg.2⟩⟩⟩
      (fun g hg => rs.det g hg.2) (od _ (hR v) (lR v hv))
  choose! N fN uN hN using sh'
  obtain ⟨M, fM, uM, leM⟩ := up_fin fin.toFinset N fun v hv => ⟨fN v hv, uN v hv⟩
  obtain ⟨M', fM', le', nml, u'⟩ := exists_normal' fM
  refine ⟨M', fM', u' l uM, fun Q hQ lQ K hK fK hI hL => ?_⟩
  have pQ : (Q.under (𝓞 F)).IsPrime := Ideal.IsPrime.under _ _
  have lv : (l : 𝓞 F) ∈ Q.under (𝓞 F) := by simpa using lQ
  let v : Pl F := ⟨Q.under (𝓞 F), pQ, fun h => by
    rw [h, Ideal.mem_bot] at lv
    exact (Fact.out : l.Prime).ne_zero (by exact_mod_cast lv)⟩
  have hv : v ∈ fin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact Ideal.dvd_span_singleton.2 lv
  have := (hR v).isPrime
  obtain ⟨g, hg, e⟩ := trans_primes F (R v) Q (ho v)
  rw [e] at hI hL ⊢
  refine peuRamifiee_smul (hR v) rs.fz.1 hK hg ?_
  have : FiniteDimensional ℚ (cj g K) := IntermediateField.finiteDimensional_map _
  refine hN v hv _ (fun x hx => mem_conjField_iff.2 ?_) this (fun h hh => mem_gal_conjField_iff₂.2 ?_) fun h hh => ?_
  · have : g x = x := mem_Gal.1 hg x hx
    rw [this]; exact hK hx
  · exact hI (mem_Ine_smul.2 (by simpa [mul_assoc] using hh))
  · have e : g * h * g⁻¹ ∈ loc K (g • R v) := ⟨mem_Dec_smul.2 (by simpa [mul_assoc] using hh.1), mem_gal_conjField_iff₂.1 hh.2⟩
    have e2 := nml g⁻¹ _ (hL e)
    have e3 : g⁻¹ * (g * h * g⁻¹) * g⁻¹⁻¹ = h := by group
    rw [e3] at e2
    exact Gal_anti ((leM v hv).trans le') e2
end TotallyRealModularity
