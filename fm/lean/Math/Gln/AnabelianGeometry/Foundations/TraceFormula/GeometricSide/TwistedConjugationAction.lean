import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.OrbitalSums
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.Part03
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOneDivisor.DegreeLemmas
noncomputable section
open Classical Polynomial Matrix MulAction
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K}

theorem constMonoidHom_injective (hX : X.IsValidConstantExtension) : Function.Injective (Pi.constMonoidHom (P X.kb X.L) (G X k)) := by
  have := hX.1
  have := FunctionFieldLFunctionRoots.nonempty_place_of_isFunField₂ (FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1) hX.2.2.1
  exact Function.const_injective

theorem finite_rational_stabilizer₂ (h0 : E0) (hF : SupportedCharpolySet) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {N'} {g : ExtendedMatrixFamily X k} (hg : IsAdelicFamily g) : Finite {γ // IsInPrincipalCongruenceLevel N' (g⁻¹ * cst γ * g)} := by
  obtain ⟨b, hb, -⟩ := exists_place_map_ov_iff_finite_fibers h0 hX
  refine ((hF ka K X ℚ k hX hk 0 ∅ (fun u => if ∀ V, u V ∈ Kx k V then 1 else 0) 0 ⟨le_rfl, fun _ _ => rfl, by simp, fun u c _ h => ?_⟩).2 g g hg hg).subset
    (t := {γ | IsInPrincipalCongruenceLevel N' (g⁻¹ * cst γ * g)}) fun γ h => ?_
  · refine if_congr ⟨fun e x _ => mem_level_zero_iff_forall_over.2 fun V hV => ?_, fun e V => ?_⟩ (by simp) rfl
    · simpa using mul_mem (e V) (inv_mem (h x V hV).1)
    · simpa using mul_mem (mem_level_zero_iff_forall_over.1 (e _ (by simp)) V ((hb _ _).2 rfl)) (h _ V ((hb _ _).2 rfl)).1
  · exact (if_pos fun V => (h V).1).trans_ne one_ne_zero

def TwistedConjugationSet (X : Ce ka K) (k : ℕ) : Type := G X k

theorem classSumOverCentralizer_of_premises : E0 → ClosureApproximationDescent → TwistedClassNorms → OrbitSumFubini → SupportedCharpolySet → ClassSumOverCentralizer := by
  intro h0 hB _ hG hF ka K _ _ _ X Om _ _ k hX hk N N' T Φ Φx δ d hP H F Γ hs
  let _ : MulAction (G X k) (ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N') := MulAction.compHom _ (Pi.constMonoidHom (P X.kb X.L) (G X k))
  let _ : MulAction (G X k) (TwistedConjugationSet X k) :=
    { smul := fun u (y : G X k) => u * y * (tg X u)⁻¹
      one_smul := fun (y : G X k) => show 1 * y * (tg X 1)⁻¹ = y by simp
      mul_smul := fun u v (y : G X k) => show u * v * y * (tg X (u * v))⁻¹ = u * (v * y * (tg X v)⁻¹) * (tg X u)⁻¹ by simp [mul_assoc] }
  have ho : ∀ (γ : G X k) (g : ExtendedMatrixFamily X k), ∃ h, IsInPrincipalCongruenceLevel N' h ∧ (γ • (g : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N')).out = cst γ * g * h := fun γ g =>
    (QuotientGroup.mk_out_eq_mul (LevelSubgroup₇ X k N') (cst γ * g)).elim fun h e => ⟨h, mem_jn_iff_kn.1 h.2, e⟩
  have h1 : ∀ (γ : G X k) (g : ExtendedMatrixFamily X k) y, TwistedKernelSummand Φ d (γ • (g : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N')).out (γ * y * (tg X γ)⁻¹) = TwistedKernelSummand Φ d g y := fun γ g y => by
    obtain ⟨h, hh, e⟩ := ho γ g
    rw [e, twistedKernelSummand_invariant h0 hB hX hk hP H hh]
  let δ' : TwistedConjugationSet X k := δ
  let f : (ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N') × TwistedConjugationSet X k → Om := fun z => if z.2 ∈ orbit (G X k) δ' then TwistedKernelSummand Φ d z.1.out z.2 else 0
  have hv : ∀ (γ : G X k) z, f (γ • z) = f z := fun γ z => by
    refine if_congr ⟨fun h => ?_, fun h => mapsTo_smul_orbit γ _ h⟩ ?_ rfl
    · simpa using mapsTo_smul_orbit γ⁻¹ _ h
    · have := h1 γ z.1.out z.2
      rwa [QuotientGroup.out_eq'] at this
  have hF' : (fun c => f (c, δ')) = F := funext fun c => if_pos (mem_orbit_self _)
  have hH : ∀ g, g ∈ TwistedCentralizer₂ X δ ↔ g • δ' = δ' := fun g => by
    rw [← inv_mem_iff, mem_zc_iff, map_inv, inv_inv]; rfl
  have st : ∀ (g : ExtendedMatrixFamily X k) γ, γ ∈ stabilizer (G X k) (g : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N') ↔ IsInPrincipalCongruenceLevel N' (g⁻¹ * cst γ * g) := fun g γ => by
    rw [← mem_jn_iff_kn, mul_assoc, ← QuotientGroup.eq, eq_comm]; rfl
  obtain ⟨t1, t2⟩ := orbital_sum_transfer ((Pi.constMonoidHom (P X.kb X.L) (G X k)).subgroupMap (TwistedCentralizer₂ X δ))
    (fun a b h => Subtype.ext (constMonoidHom_injective hX (congrArg Subtype.val h))) (id : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N' → _) Function.injective_id (fun _ _ => rfl)
    (fun g _ _ _ => MonoidHom.subgroupMap_surjective _ _ g) F hs.1.1 fun y _ => ⟨1, y, (one_smul _ _).symm⟩
  obtain ⟨t3, t4⟩ := orbit_sum_prod_eq_finsum_div_stabilizer hG δ' (TwistedCentralizer₂ X δ) hH f hv (fun z hz => by
    obtain ⟨⟨g, e⟩, a⟩ := ite_ne_right_iff.1 hz
    refine ⟨⟨g, e.symm⟩, ?_⟩
    have := finite_rational_stabilizer₂ h0 hF hX hk (N' := N') (ite_ne_right_iff.1 a).1.1
    rw [← z.1.out_eq']
    exact .of_equiv _ (Equiv.subtypeEquivRight (st _)).symm) (hF' ▸ t2.2 hs)
  let j : Cls N' k → orbitRel.Quotient (G X k) (ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N') := Quot.lift (fun g => Quotient.mk _ (g : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N')) fun g g' ⟨γ, h, hh, e⟩ =>
    (Quotient.sound (s := orbitRel _ _) ⟨γ, by rw [e, QuotientGroup.mk_mul_of_mem _ (mem_jn_iff_kn.2 hh)]; rfl⟩).symm
  have hj : Function.Injective j := by
    rintro ⟨a⟩ ⟨b⟩ h
    obtain ⟨γ, e⟩ := Quotient.exact h
    exact (Quot.sound ⟨γ, _, mem_jn_iff_kn.1 (QuotientGroup.eq.1 e), (mul_inv_cancel_left (cst γ * b) a).symm⟩).symm
  have jo : ∀ c, ∃ γ : G X k, γ • ((Quot.out c : ExtendedMatrixFamily X k) : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N') = (j c).out := fun c => by
    conv => enter [1, γ, 2]; rw [← Quot.out_eq c]
    exact exists_smul_eq_orbit_out _
  have ob : ∀ y : G X k, (∃ u, y = u⁻¹ * δ * tg X u) ↔ (show TwistedConjugationSet X k from y) ∈ orbit (G X k) δ' := fun y =>
    ⟨fun ⟨u, e⟩ => ⟨u⁻¹, show u⁻¹ * δ * (tg X u⁻¹)⁻¹ = y by simp [e]⟩, fun ⟨u, e⟩ => ⟨u⁻¹, by rw [inv_inv, map_inv]; exact e.symm⟩⟩
  have fm : ∀ (g : ExtendedMatrixFamily X k) (y : G X k), f (g, y) = if ∃ u, y = u⁻¹ * δ * tg X u then TwistedKernelSummand Φ d g y else 0 := fun g y =>
    if_congr (ob y).symm (by simpa using h1 1 g y) rfl
  refine ⟨(t3.preimage hj.injOn).subset fun c ⟨a, b, u, hu⟩ => ?_, ?_⟩
  · obtain ⟨γ, e⟩ := jo c
    refine ⟨γ • (show TwistedConjugationSet X k from u⁻¹ * δ * tg X u), ?_⟩
    rw [← e]
    refine ((hv γ (_, _)).trans (fm _ _)).trans_ne ?_
    rwa [if_pos ⟨u, rfl⟩, TwistedKernelSummand, if_pos ⟨a, b⟩]
  · refine Eq.trans ?_ (t4.symm.trans (hF' ▸ t1))
    rw [← finsum_comp_injective_of_support j hj _ fun o _ => ⟨Quot.mk _ o.out.out, by
      show Quotient.mk _ _ = _
      rw [QuotientGroup.out_eq', Quotient.out_eq]⟩]
    refine finsum_congr fun c => ?_
    obtain ⟨γ, e⟩ := jo c
    rw [← e, Nat.card_congr (nonempty_stabilizer_equiv γ _).some, ← finsum_comp_equiv (MulAction.toPerm γ), Nat.card_congr (Equiv.subtypeEquivRight (st _))]
    have : ∀ y : G X k, f (γ • ((Quot.out c : ExtendedMatrixFamily X k) : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N'), MulAction.toPerm γ (show TwistedConjugationSet X k from y)) = _ := fun y => (hv γ (_, _)).trans (fm _ y)
    rw [finsum_congr (α := TwistedConjugationSet X k) this, finsum_eq_if]
    split_ifs with a
    · congr 1
      exact finsum_congr fun y => finsum_eq_if.trans (if_congr Iff.rfl (if_pos a).symm rfl)
    · simp [TwistedKernelSummand, a]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
