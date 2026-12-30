import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.BaseFibres
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B

theorem fibrePropertyOf_of_kummerCoversMatch (l : ℕ) (k L k' L' : Type) [Field k] [Field L] [Algebra k L] [Field k']
    [Field L'] [Algebra k' L'] :
    ∀ be : HPlace k L ≃ HPlace k' L', FieldMapData l be → ∀ (h : L) (E : HDiv k L), IsNonconstantFunction k h →
      IsDivOf k L h E → IsReducedDivisor E → E ≠ 0 → ∀ h' : L', IsDivOf k' L' h' (DivisorPushforward be E) →
        KummerCoversMatch l be h h' → FibrePropertyOf be h h' := by
  intro be I h E _ hE hred hE0 h' hE' hcov
  obtain ⟨L₁, L₁', _, _, _, _, _, _, _, _, be₁, y, y', hF₁, hF₁', hdim, hdim', hy, hy', hprin₁,
    hov⟩ := hcov
  haveI := I.closed
  haveI := I.closed'
  obtain ⟨-, hu, hdv, -, hinf, -, -⟩ := PadicSections.V.CBaseT_base k L I.fun_field
  obtain ⟨-, hu', hdv', -, hinf', -, -⟩ := PadicSections.V.CBaseT_base k' L' I.fun_field'
  obtain ⟨-, hu₁, hdv₁, hL₁, -, hdeg₁, -⟩ := PadicSections.V.CBaseT_base k L₁ hF₁
  obtain ⟨-, hu₁', hdv₁', hL₁', -, hdeg₁', -⟩ := PadicSections.V.CBaseT_base k' L₁' hF₁'
  have H : KummerCoverMatchHypotheses l be be₁ h E h' y y' :=
    { prime := I.prime, lk := I.char_ne, lk' := I.char_ne', u := hu, u' := hu', u₁ := hu₁,
      u₁' := hu₁', dv := hdv, dv' := hdv', dv₁ := hdv₁, dv₁' := hdv₁', deg₁ := hdeg₁,
      deg₁' := hdeg₁', L0₁ := hL₁, L0₁' := hL₁', ne := hinf.nonempty, ne' := hinf'.nonempty,
      hE := hE, hE' := hE', red := hred, E0 := hE0, hy := hy, hy' := hy', dim := hdim,
      dim' := hdim', placeLiesOverIff := hov, principal_iff_push := hprin₁ }
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed₃ I.prime.pos I.char_ne
  obtain ⟨ζ', hζ'⟩ := exists_isPrimitiveRoot_of_isAlgClosed₃ I.prime.pos I.char_ne'
  exact fibrePropertyOf_of_isPrimitiveRoot H I.memPrincipalIff hζ hζ' fun c => IsAlgClosed.exists_pow_nat_eq c I.prime.pos

end G
end PadicSections
