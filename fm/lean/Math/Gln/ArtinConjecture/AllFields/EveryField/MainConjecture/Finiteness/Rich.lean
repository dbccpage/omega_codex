import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.End
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Disc
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Sheet
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.UltrapowerPolydisc
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Removal
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleFiniteness
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt IsLocPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open scoped PowerSeries
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W Λ A R O : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing Λ] [IsCNL Λ]
  [CommRing A] [IsCNL A] [Algebra ℤ_[p] A] [CommRing R] {S T : F.Lev} (𝔣 : Frame W n T) (𝔫 : Sh.Num F) {U : GPt F n Λ} {P : Rep p n A} {𝔞 : Ideal A} {X : Set (Place p)} {Q : GPt F n A⟦X⟧}

theorem local_hom [CommRing O] [IsCNL O] [Algebra O Λ] [IsLocalHom (algebraMap O Λ)] {D : Dat F n Λ} (h : ∀ c, D.co c ∈ maximalIdeal Λ) : IsLocalHom (D.hom O).toRingHom :=
  ⟨((Ser.isLocalHom_iff (D.hom O)).2 fun c => by rw [Dat.hom, Ser.ev_X h]; exact h c).1⟩

variable [IsDomain Λ]

variable {𝔣 𝔫} in
theorem exists_normal [IsIntegrallyClosed Λ] {h : 𝕋 (OO W) F n →+* Λ} (a : Simple 𝔣 𝔫 (RingHom.ker h)) :
    ∃ θ, IsVal 𝔣 𝔫 h ⊥ (.id Λ) θ ∧ ∀ T, Central 𝔫 T → h.IsIntegralElem (θ T) := by
  obtain ⟨K, _, g, ker, int⟩ : ∃ (K : Type) (_ : Field K) (g : Λ →+* K), Function.Injective g ∧ ∀ x, g.IsIntegralElem x → ∃ y, g y = x :=
    ⟨FractionRing Λ, inferInstance, algebraMap _ _, IsFractionRing.injective _ _, fun _ => IsIntegrallyClosed.isIntegral_iff.1⟩
  have k := RingHom.ker_comp_of_injective h ker
  obtain ⟨_, val, ⟨ei, c, -, e⟩, -⟩ := a.on k
  let _ := ((g.comp h).comp 𝔣.ι).toAlgebra
  obtain ⟨N, fg, hN⟩ := (a.tight k).bounded
  have := RankInduction₂.Fr.completeNoetherianLocal_powerSeries W (Fin 𝔣.r)
  have := RankInduction₂.Fr.isCNL_ultrapower 𝔣.Λ
  have : IsNoetherianRing (OO 𝔣.Λ) := by cases this; assumption
  have i (T) (cen : Central 𝔫 T) : IsIntegral (OO 𝔣.Λ) (val T) := .of_mem_of_fg (Algebra.adjoin _ {val T}) (fg.of_le (by
    rw [Algebra.adjoin_eq_span, Submodule.span_le, ← Submonoid.powers_eq_closure]
    rintro _ ⟨j, rfl⟩; exact (hN _ _ ((a.sc k ⟨ei, c, e⟩ cen).pow j)).1)) _ (Algebra.subset_adjoin rfl)
  replace i (T cen) : (g.comp h).IsIntegralElem (val T) := RingHom.IsIntegralElem.of_comp (f := 𝔣.ι) (i T cen)
  choose! θ eq using fun T cen => int _ (i T cen).of_comp
  exact ⟨θ, ⟨bot_le, K, _, g, val, (RingHom.injective_iff_ker_eq_bot g).1 ker, ⟨ei, c, e⟩, fun T cen => ⟨θ T, 1, one_ne_zero, by rw [map_one, one_mul, eq T cen], one_mul _⟩⟩,
    fun T cen => .of_map ker (eq T cen ▸ i T cen)⟩

theorem mult_le_mult_eig_disc_end [FFinite p Λ] [Algebra ℤ_[p] Λ] [Algebra (OO W) Λ] [IsScal p R] [Algebra ℤ_[p] R] [Algebra (OO W) R] [IsLocalHom (algebraMap (OO W) R)] (inp : Inputs) (ne : 𝔞 ≠ ⊤)
    (d : IsDisc P 𝔞 X S Q) (u : IsUniv (OO W) (.std F X) T U) (le : S ≤ T) {𝔰} (on : OnSheet T U 𝔰) (ψ : A →+* R) [IsLocalHom ψ] :
    RingHom.ker ((pointData U).hom (OO W)) ≤ RingHom.ker (((P.dat F).map ψ).hom (OO W)) ∧ 𝔫.MultiplicityLowerBound (eig 𝔣 (((P.dat F).map ψ).hom (OO W)).toRingHom) ⊥ ∧ ∀ 𝒜, 𝒜 = ⊥ ∨ 𝒜 = ⊤ → ∀ V k,
      𝔫.mult 𝒜 V (eig 𝔣 ((pointData U).hom (OO W)).toRingHom) ⊥ k ≤ 𝔫.mult 𝒜 V (eig 𝔣 (((P.dat F).map ψ).hom (OO W)).toRingHom) ⊥ k := by
  have := u.loc
  have m (c) : ((P.dat F).map ψ).co c ∈ maximalIdeal R := by rw [co_map]; exact map_nonunit ψ _ (dat_mem d ne c)
  have := local_hom (O := OO W) m
  have := local_hom (O := OO W) (pointData_mem u.pt)
  obtain ⟨z, hz⟩ := exists_along ψ d u le
  have ker := hz.ker_le d ne u.pt
  have rel := rel_le (O := OO W) u.pt on.isRep
  have of := Sh.SolutionCorrespondence.eig_of 𝔣 ((pointData U).hom (OO W)).toRingHom (P := U) (by rw [map_hom (pointData_mem u.pt)]; exact ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩) rel
  have rich := (𝔫.rich_and_mult_bot_eq_top_of_seed inp.ord on.f1 on.deep on.large on.isRep of on.seed (𝔭 := ⊥) bot_le on.char
    (fun j z => (on.ind j).elim fun r h => (h.2.2 j).1 (bot_le (a := r) z) rfl) fun j => (on.ind j).imp fun _ h => ⟨h.2.1, bot_le, h.1, h.2.2⟩).1
  have := ParallelLoci.isNoetherianRing_quotient_ker_of_rich 𝔣 𝔫 ((pointData U).hom (OO W)).toRingHom on.deep rel rich
  have mono (𝒜) := ParallelLoci.mult_le 𝔣 𝔫 ((pointData U).hom (OO W)).toRingHom on.deep (((P.dat F).map ψ).hom (OO W)).toRingHom ker (𝒜 := 𝒜)
  exact ⟨ker, fun 𝒜 h k => (rich 𝒜 h k).trans (mono 𝒜 h _ _), mono⟩

theorem simple_end [OverWitt p W] [FFinite p Λ] [Algebra ℤ_[p] Λ] [Algebra (OO W) Λ] [IsScal p R] [Algebra (OO W) R] [IsLocalHom (algebraMap (OO W) R)] (inp : Inputs) (tu : IsTuple (wildLev F) P) (ne : 𝔞 ≠ ⊤)
    (d : IsDisc P 𝔞 X S Q) (u : IsUniv (OO W) (.std F X) T U) (le : S ≤ T) {𝔰} (on : OnSheet T U 𝔰) (ψ : A →+* R) [IsLocalHom ψ] :
    Simple 𝔣 𝔫 (RingHom.ker ((pointData U).hom (OO W))) ∧ Simple 𝔣 𝔫 (RingHom.ker (((P.dat F).map ψ).hom (OO W))) := by
  have _ := (padicIntHom p R).toAlgebra
  have := u.loc
  have m (c) : ((P.dat F).map ψ).co c ∈ maximalIdeal R := by rw [co_map]; exact map_nonunit ψ _ (dat_mem d ne c)
  have := local_hom (O := OO W) m
  obtain ⟨ker, rich, mono⟩ := mult_le_mult_eig_disc_end 𝔣 𝔫 inp ne d u le on ψ
  have poor := poor_top_and_poor_bot_eig 𝔣 𝔫 tu on.deep ψ (dat_mem d ne) ((rel_le u.pt on.isRep).trans ker) rich
  have s := on.simple (𝔣 := 𝔣) (𝔫 := 𝔫) inp fun V a s => (Finset.sum_le_sum fun k _ => mono _ (.inr rfl) V k).trans (poor.1 V a s)
  have := RingHom.ker_isPrime (((P.dat F).map ψ).hom (OO W))
  exact ⟨s, s.simple_of_poor_specialisation _ poor.2 ker le_rfl⟩

end ArtinAllFields.EF.MC.TupleFiniteness
