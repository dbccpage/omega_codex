import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Eigenvalues
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Line.TopDegree
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.Frame
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.NumberLocal
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Removal
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleFiniteness
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt IsLocPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W Λ O : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W]
  [CommRing Λ] [IsCNL Λ] [IsDomain Λ] [CommRing O] [IsScal p O] [Algebra ℤ_[p] O] [Algebra (Witt p) O] [Algebra (OO W) (OO O)]
  {S : F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → Λ} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) {P : Rep p n O}

open scoped RankInduction₂.Fr

theorem FinitenessOnLine.exists_numbers (rep : IsRep E F.G (wildLev F).set P) : ∃ δ : _ → (wildLev F).H →* Oˣ, Numbers δ P ∧ ∀ c, (P.dat F).co c ∈ maximalIdeal O := by
  have m (v : (wildLev F).primes) := (wildLev F).mem_primes.1 v.2
  obtain ⟨δ, nb, -⟩ := Interpolation₂.exists_of_loc rep m (by simp) (fun u h => ⟨⟨F.prime u, by simpa⟩, by simp⟩) fun v => Interpolation₂.isLoc_wild rep (m v)
  refine ⟨δ, nb, ?_⟩
  rintro ((_ | ⟨v, g, i⟩) | _ | ⟨v, i⟩)
  · exact zero_mem _
  · have := Interpolation₂.numbers_small rep nb i ((wildLev F).loc v.1.place g.1)
    rwa [nb.wild _ v.2 g.1.1 ⟨g.2, g.1.2⟩] at this
  · exact zero_mem _
  change (Interpolation₂.tm P (frob v.1) - 1).charpoly.coeff i ∈ _
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, ← Matrix.charpoly_map, Matrix.map_sub _ (map_sub _), Interpolation₂.tm, Interpolation₂.toMat_quot (rep.x_mem _ (frob v.1).2)]
  simp [i.2.ne]

theorem FinitenessOnLine.exists_point {k : Type} [Field k] {e : OO O →+* k} (inj : Function.Injective e) {g : 𝕋 (OO W) F n →+* OO O} (t : LValueAlgebra.Tight 𝔣 𝔫 (e.comp g))
    (rel : rel₀ (OO W) n S ≤ RingHom.ker g) (f : W →+* O) [IsLocalHom f] (witt : f.comp (algebraMap (Witt p) W) = algebraMap _ _)
    (gC : ∀ c, g (algebraMap _ _ (ultraLimitHom W c)) = ultraLimitHom O (f ∘ c)) (gX : ∀ a, g (Ser.X _ a) = Fr.const O ((P.dat F).co a)) (rep : IsRep E F.G (wildLev F).set P)
    {δ : _ → (wildLev F).H →* Oˣ} (nb : Numbers δ P) :
    ∃ Θ, 𝔬.patchedTheta.IsEig δ (P.rep F) Θ ∧ ∀ c, 𝔬.patchedTheta.IsSeq S c → ∀ y, LValueAlgebra.ActsByScalar₂ 𝔣 𝔫 (e.comp g) (𝔬.patchedTheta.seq 𝔣 c) y → y = e (ultraLimitHom O fun i => (c i.2).of Θ) := by
  obtain ⟨ψ, _, hC, hψ⟩ := Interpolation₂.exists_psi 𝔣 f (.id _) gC gX (exists_numbers rep).choose_spec.2
  have ij : Function.Injective (Fr.const O) := (FaithfulSMul.algebraMap_injective _ (UltraRing (UltraRing O))).comp (FaithfulSMul.algebraMap_injective O (UltraRing O))
  have hj (a) : Fr.const O (ψ a) = g (𝔣.ι (ultraLimitHom _ fun _ => a)) := (hψ fun _ => a).symm
  obtain ⟨x, ae, hx⟩ : ∃ x : Sh.StageRingProduct (Sh.TruncatedStageRing O) →+* k, Sh.FactorsThroughGerm x ∧ ∀ a, x (Sh.red O a) = e (ultraLimitHom O a) :=
    ⟨e.comp (Sh.lim O), Sh.FactorsThroughGerm.comp (x := Sh.lim O) (Sh.factorsThroughGerm_of_isLim (A := UltraRing (UltraRing O)) (Sh.isLim_lim O)) e, fun a => congrArg e (Sh.lim_red O a)⟩
  have hc (a) : x (algebraMap O _ a) = e (Fr.const O a) := hx fun _ => a
  refine ((last_top t).exists_wild 𝔬 t.1 𝔣.small ψ (fun w => (congrArg ψ MvPowerSeries.algebraMap_apply).trans ((hC _).trans (RingHom.congr_fun witt w))) ae
    (fun c h => ij (inj (by rw [← hc, h, map_zero, map_zero])))
    (fun a => (congrArg e ((congrArg (g.comp 𝔣.ι) (Sh.lim_red _ a)).trans (hψ a))).trans (hx _).symm) (Interpolation₂.numbers_small rep nb) (fun i => ?_) (fun v i => ij ?_) (P.rep F)
    fun a => ?_).imp fun Θ h => ⟨h.1, fun c s y sc => (h.2 c s y ⟨Th.central 𝔬 s, sc⟩).trans (hx _)⟩
  · refine Interpolation₂.wild_ext (δ' := (δ i).comp (S.mapH _ le_rfl).toMonoidHom) fun v b => Units.ext (ij ?_)
    refine (hj _).trans (((RingHom.sub_mem_ker_iff g).1 (rel (𝔣.δ v b i))).trans ((g.map_add 1 (Ser.X _ (.par (.δ v b i)))).trans ?_))
    change _ = Fr.const O (δ i (S.mapH _ le_rfl (S.loc _ _)))
    rw [gX, Fld.Lev.levelNormHom_loc _ _ _ (Gal.wildLev_le S v.2) b.1.2, nb.wild _ v.2 b.1.1 ⟨b.2, b.1.2⟩]; simp [Dat.co, Par.co, Rep.dat]
  · rw [hj, 𝔣.η]; exact gX (.η _ i)
  rw [hc, rep.rep_apply, ← Interpolation₂.rev_eq (d := P.dat F) (v := ⟨a.1, LValueAlgebra.tame a.1.2.2⟩) rfl]
  exact congrArg e ((Fr.map_rev g (P' := (P.dat F).map (Fr.const O)) (fun i => gX (.a _ i)) _).trans (Fr.map_rev _ (P := P.dat F) (fun _ => rfl) _).symm)

theorem FinitenessOnLine.hom_eq (f : W →+* O) [IsLocalHom f] (alg : ∀ c, algebraMap (OO W) (OO O) (ultraLimitHom W c) = ultraLimitHom O (f ∘ c)) {d : Dat F n O} (m : ∀ c, d.co c ∈ maximalIdeal O) (a) :
    (d.map (Fr.const O)).hom (OO W) (Ser.X _ a) = Fr.const O (d.co a) := by
  obtain ⟨ρ, _, hρ⟩ : ∃ ρ : OO W →+* OO O, IsLocalHom ρ ∧ ∀ c, ρ (ultraLimitHom W c) = ultraLimitHom _ (f ∘ c) :=
    ⟨UltraRing.map (UltraRing.map f), inferInstanceAs (IsLocalHom (UltraRing.map (UltraRing.map f))), fun _ => rfl⟩
  have su : Function.Surjective (ultraLimitHom W) := (UltraRing.mk_surjective.comp (UltraRing.mk_surjective (A := W)).comp_left).forall.2 fun a => ⟨fun i => a i.1 i.2, rfl⟩
  obtain rfl : ρ = algebraMap _ _ := RingHom.ext (su.forall.2 fun c => by rw [alg, hρ])
  have co : ∀ a, (d.map (Fr.const O)).co a = Fr.const O (d.co a) := by rintro ((_ | _) | _ | _) <;> simp [Dat.co, Par.co]
  rw [Dat.hom, Ser.ev_X fun a => co a ▸ map_nonunit _ _ (m a), co]

theorem exists_line {h : 𝕋 (OO W) F n →+* Λ} [IsLocalHom h] (a : Simple 𝔣 𝔫 (RingHom.ker h)) (v : IsVal 𝔣 𝔫 h ⊥ (.id Λ) θ)
    (f : W →+* O) [IsLocalHom f] (witt : f.comp (algebraMap (Witt p) W) = algebraMap _ _) (alg : ∀ c, algebraMap (OO W) (OO O) (ultraLimitHom W c) = ultraLimitHom O (f ∘ c))
    (rep : IsRep E F.G (pPlaces p) P) {g : 𝕋 (OO W) F n →+* OO O} (hg : g = ((P.dat F).map fun r => ultraLimitHom O fun _ => r).hom (OO W))
    (le : RingHom.ker h ≤ RingHom.ker g) (a' : Simple 𝔣 𝔫 (RingHom.ker g)) :
    ∃ (δ : _ → (wildLev F).H →* Oˣ) (Θ : _), Numbers δ P ∧ (∀ i a, (δ i a).1 - 1 ∈ maximalIdeal O) ∧ 𝔬.patchedTheta.IsEig δ (P.rep F) Θ ∧ ∀ c, 𝔬.patchedTheta.IsSeq S c →
      ∃ x y, g y ≠ 0 ∧ h y * θ (𝔬.patchedTheta.seq 𝔣 c) = h x ∧ g y * ultraLimitHom O (fun i => (c i.2).of Θ) = g x := by
  obtain ⟨δ, nb, m⟩ := FinitenessOnLine.exists_numbers rep
  obtain ⟨k, _, e, inj⟩ : ∃ (k : Type) (_ : Field k) (e : OO O →+* k), Function.Injective e := ⟨FractionRing (OO O), _, _, IsFractionRing.injective _ _⟩
  have ke := RingHom.ker_comp_of_injective g inj
  obtain ⟨Θ, eig, lim⟩ := FinitenessOnLine.exists_point 𝔬 inj (a'.tight ke) a'.rel f witt (fun c => by rw [hg, ← alg]; exact AlgHom.commutes ..) (by rw [hg]; exact FinitenessOnLine.hom_eq f alg m) rep nb
  refine ⟨δ, Θ, nb, Interpolation₂.numbers_small (S := wildLev F) rep nb, eig, fun c s => ?_⟩
  obtain ⟨-, K, _, j, val, ij, has, v⟩ := v
  rw [← RingHom.injective_iff_ker_eq_bot] at ij
  have kj := RingHom.ker_comp_of_injective h ij
  have cen := Th.central 𝔬 (𝔣 := 𝔣) s
  obtain ⟨_, t, t0, q, rfl⟩ := v _ cen
  replace q := mul_left_cancel₀ ((map_ne_zero_iff j ij).2 t0) (q.trans (j.map_mul ..))
  obtain ⟨z, ⟨x, y, ne, b, b'⟩, sc⟩ := (a.tight kj).rigid (a'.tight ke) (by rwa [kj, ke]) cen (a.sc kj has cen)
  exact ⟨x, y, (map_ne_zero_iff e inj).1 ne, ij (by rw [j.map_mul, ← q]; exact b), inj (by rw [e.map_mul, ← lim c s z sc]; exact b')⟩

end ArtinAllFields.EF.MC.TupleFiniteness
