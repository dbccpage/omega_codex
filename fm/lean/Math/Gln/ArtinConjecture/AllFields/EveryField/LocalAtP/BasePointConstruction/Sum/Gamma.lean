import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.Existence
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.BasePoint
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.ChainPoint
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.FamilyDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.InitialPoints
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.GrowthAtP.ClassesHomomorphism
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem fam_root (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) :
    Fam s A (rootPt O s l h) := by
  have hP := pre_root (O := O) (A := A) s l h
  refine ⟨fun a n => ?_, fun a n c k hck => ?_, fun n hn k e => ?_⟩
  · obtain ⟨M, hr, hδ⟩ := (hP.pt a n).chars
    exact ⟨(hP.pt a n).ev, hP.small a n, (hP.pt a n).l, (hP.pt a n).t,
      ⟨fv D a n M, fun x => constantCoeff_fv_chainPoint a n M x, hr, hδ⟩, hP.charts a n, base_of_pre s h (hP.pt a n), hP.pt a n⟩
  · obtain ⟨φ, inj, eq⟩ := hP.sub a n c k hck
    exact ker_along _ φ inj eq (hP.pt a n).ev (hP.pt (a + c) k).ev (hP.small a n) (hP.small (a + c) k)
  · obtain ⟨φ, inj, eq⟩ := hP.symm n hn k e
    exact ker_along _ φ inj eq (hP.pt 0 n).ev (hP.pt 0 k).ev (hP.small 0 n) (hP.small 0 k)

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem sum_free (B : Bases O A) (a n : ℕ) :
    ∀ᶠ S in far A, FreeAt 0 D.F S (B.pt a n) ∧ parallelDiagonalIdeal O 0 ∅ S ≤ B.pt a n := by
  have h := B.isBase a n
  obtain ⟨T, l⟩ := h.level
  have st : Std D (0 : Exp Empty n) D.F := ⟨isAssociativeExponents_zero, .inr rfl⟩
  filter_upwards [IsBig.free st T.2 h.toIsBig ((le_sup_left.trans le_sup_left).trans l)
    (fun e => (D.c_notMem (D.K_le_k (e.le D.c_mem))).elim), Lo.far_core st.1 T l] with S fr cr
  refine ⟨fr, le_trans (sup_le_sup_left (Ideal.span_mono ?_) _) cr⟩
  rintro r ⟨v, m, -⟩
  exact absurd m (Set.notMem_empty v)

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem sum_gamma (s : Seeds D)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) (S : A.Level) :
    IsAnti D D.F ∅ s.γ₁ ∧ (∀ w ∈ pPlaces p, ∃ g ∈ w.I ⊓ D.K.G, s.γ₁ g ≠ 0) ∧ ∀ v ∈ S.1.primes, ¬ Wild v → s.γ₁ (frob v) ≠ 0 := by
  have le : D.F.toSubgroup ⊓ D.E.E.toSubgroup ≤ s.F'.toSubgroup ⊓ D.E.E.toSubgroup :=
    inf_le_inf_right _ s.galois.le
  have a := s.anti₁
  refine ⟨⟨fun g hg k hk => a.add g (le hg) k (le hk), a.cont.mono fun _ hg => le hg, fun g hg => a.anti g (le hg),
    fun w hw g hg => a.unr w hw g (le hg)⟩, fun w hw => ?_, fun v hv nw => (h v ?_).2.2⟩
  · obtain ⟨g, hg, g0⟩ := s.ne₁.1 w hw
    by_contra! z
    have hE : g ∈ D.E.E.toSubgroup := by
      obtain ⟨x, -, rfl⟩ := D.B.exists_place hw
      obtain ⟨t, rfl⟩ := D.B.mem_D.1 ((D.B.place x).I_le_D hg.1)
      exact D.E_eq ▸ D.B.auxElement_mem_limitFieldOfE
    exact g0 (ClsHom.eq_zero_of_open (T := w.I ⊓ (s.F'.toSubgroup ⊓ D.E.E.toSubgroup))
      (fun x hx y hy => a.add x hx.2 y hy.2) D.K.K (fun x hx hK => z x ⟨hx.1, hK⟩) g ⟨hg.1, hg.2, hE⟩)
  · exact (S.2.2 v.place ((Fld.Lev.mem_primes _).1 hv)).resolve_left nw

end ArtinAllFieldsProofs.GrowthAtP
end
end
