import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Existence
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Level
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Corank
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}

variable {𝒜 : Base O (n + 1) b S} {z : Point 𝒜.A} {V : Finset F.Prime} {i : Fin (n + 2)}

theorem nonempty_view (H : Imports F Th n) (ready : Ready (n + 1) b S) (sp : (z.comap 𝒜.ι).Special V i j.succ)
    (kind : (∀ v ∈ V, Deep v) ∨ ∃ α, (z.comap 𝒜.ι).ker = (upt (n + 1) b S).rootIdeal α ⊔ I0 (n + 1) b S) :
    Nonempty (View (Th := Th) S j 𝒜 z.ker) := by
  exact CollisionDescent.nonempty_view H ready sp kind

namespace View
variable (𝒱 : View (Th := Th) T j 𝒜 z.ker) (H : Imports F Th n) {y : Ideal 𝒱.W}
include H

section up
variable {T' : F.Lev} {σ' : Spot Th T' j} {e' : σ'.Seed} (U : 𝒱.e.Up e')

theorem up_spec : IsLocalHom (𝒱.k.comp U.onX) ∧ IsLocalHom (𝒱.ω.comp U.onΛ) ∧
    𝒜.Sends (𝒱.c.comp 𝒱.f) ((σ'.δ.map e'.φ).map (𝒱.k.comp U.onX)) ∧ ∀ x w, 𝒱.ω (U.onΛ (σ'.π x)) = Ideal.Quotient.mk _ w →
      𝒱.k (U.onX (e'.φ x)) - 𝒱.c w ∈ (Ideal.span (𝒱.f ∘ 𝒜.P.t '' Set.Ici j)).map 𝒱.c := by
  exact CollisionDescent.up_spec 𝒱 H U

abbrev up (fam' : σ'.Family b) : View (Th := Th) T' j 𝒜 z.ker :=
  { W := 𝒱.W, C := 𝒱.C, f := 𝒱.f, c := 𝒱.c, σ := σ', fam := fam', e := e', k := 𝒱.k.comp U.onX, ω := 𝒱.ω.comp U.onΛ
    le := 𝒱.le.trans U.le, ready := 𝒱.ready, stalk := 𝒱.stalk, centre := 𝒱.centre, coord := 𝒱.coord, max := 𝒱.max
    comap_pow := 𝒱.comap_pow, dense := 𝒱.dense, k_local := (𝒱.up_spec H U).1, ω_local := (𝒱.up_spec H U).2.1
    sends := (𝒱.up_spec H U).2.2.1, comm := (𝒱.up_spec H U).2.2.2 }
end up

theorem 𝔢_le : 𝒱.e.𝔢 ≤ 𝒱.image 𝒱.𝔱 ∧ 𝒱.e.𝔪.map 𝒱.k ≤ 𝒱.𝔱.map 𝒱.c ∧
    𝒱.image (𝒜.AugmentationIdealModP.map 𝒱.f) = (maximalIdeal 𝒱.e.D).comap 𝒱.e.ψ := by
  exact ⟨CollisionDescent.𝔢_le 𝒱 𝒱.fam.hypU, Ideal.map_le_iff_le_comap.2 (CollisionDescent.𝔪_le 𝒱 𝒱.fam.hypU), CollisionDescent.image_I0 𝒱⟩

theorem exists_residue : ∃ g : ResidueField 𝒱.σ.B →+* ResidueField 𝒱.W,
    𝒜.Sends ((residue _).comp 𝒱.f) ((𝒱.σ.δ.map (residue _)).map g) := by
  obtain ⟨g, _, -, s⟩ := CollisionDescent.exists_closed 𝒱; have := CollisionDescent.π_local 𝒱.σ; exact ⟨ResidueField.lift (g.comp 𝒱.σ.π), s⟩

theorem corank_le (sp : ((z.comap 𝒜.ι).at 𝒱.le).Special V i j.succ) (deep : ∀ v ∈ V, Deep v → (z.comap 𝒜.ι).coranks = n + 1)
    (y : Point 𝒱.σ.Λ) (hp : (p : 𝒱.σ.Λ) ∈ y.ker) : 𝒱.fam.corank y ≤ 2 := by
  exact CollisionDescent.corank_le 𝒱 sp deep y

theorem exists_sp2_of_collision {v : T.primes} (sp : ((z.comap 𝒜.ι).at 𝒱.le).Special {v.1} i j.succ)
    (coll : ∀ g ∈ Dec v.1, (z.comap 𝒜.ι).pt.χ i g = (z.comap 𝒜.ι).pt.χ j.succ g) : ∃ s, 𝒱.σ.IsReflectionTransition v i s := by
  exact CollisionDescent.exists_sp2 𝒱 𝒱.fam.hypU sp coll

theorem exists_hom (sep : ∀ w ∈ T.primes, Deep w → (z.comap 𝒜.ι).pt.Sep w) : ∃ g : 𝒱.σ.B →+* 𝒱.W, IsLocalHom g ∧
    𝒜.Sends 𝒱.f (𝒱.σ.δ.map g) ∧ ∀ x, 𝒱.c (g x) = 𝒱.k (𝒱.e.φ x) ∧ Ideal.Quotient.mk _ (g x) = 𝒱.ω (𝒱.σ.π x) := by
  exact CollisionDescent.exists_hom 𝒱 fun w hw d _ _ ne => not_not.1 fun u => (sep w hw d ne).ne_zero (sub_eq_zero.2 ((CollisionDescent.res_iff 𝒱).1 (CollisionDescent.res_eq.2 u)))

theorem exists_hom_inv {v s} (sp : 𝒱.σ.IsReflectionTransition v i s) {x : 𝒱.σ.B} (inv : s x = x) :
    ∃ w, 𝒱.c w = 𝒱.k (𝒱.e.φ x) ∧ Ideal.Quotient.mk _ w = 𝒱.ω (𝒱.σ.π x) := by
  exact (CollisionDescent.exists_inv 𝒱 𝒱.fam.hypU sp inv).imp fun _ h => ⟨h, CollisionDescent.mk_eq 𝒱 h⟩

theorem reg_of_regAt [y.IsPrime] (le : 𝒱.𝔱 ≤ y) (free : 𝒱.σ.NoDeep (𝒱.image y)) {x : 𝒱.e.X}
    (h : RegAt 𝒱.e.φ 𝒱.e.𝔪 ((𝒱.image y).comap 𝒱.σ.π) x) : 𝒱.Reg y x := by
  exact CollisionDescent.reg_of_regAt 𝒱 𝒱.fam.hypU le free h

variable (Γ : GenericLocalData Th 𝒜)

theorem exists_isLocalHom_comp_c_eq : ∃ g : Γ.C →+* 𝒱.C, IsLocalHom g ∧ g.comp Γ.c = 𝒱.c.comp 𝒱.f := by
  exact CollisionDescent.IsStalkV.exists_isLocalHom_comp_c_eq_comp 𝒱.stalk (CollisionDescent.hull 𝒱) Γ

variable {g : Γ.C →+* 𝒱.C} (hg : g.comp Γ.c = 𝒱.c.comp 𝒱.f)
include hg

theorem exists_adm {Q} (aux : T ∈ auxiliaryLevels (n + 1) b S Q) {a : S.H} (suits : Suits (z.comap 𝒜.ι) a) {a' : T.H} (mem : a' ∈ T.U)
    (old : T.mapH S le_rfl a' = a) (new : ∀ v : T.primes, v.1.place ∉ S → ∃ τ ∈ v.1.place.I, T.part {v} a' = T.loc v.1.place τ)
    {m f₀} (ord : Γ.Order Q m (Γ.u a ^ m * f₀)) :
    ∃ f₁, 𝒱.e.φ (𝒱.σ.u (Fin.last _) a') ^ m * f₁ ∈ 𝒱.e.Adm ∧ 𝒱.k f₁ = g (Γ.j f₀) := by
  exact CollisionDescent.exists_adm 𝒱 H Γ hg aux suits mem old new ord

theorem descend {r : Γ.C} {w : 𝒱.W} (h : g r = 𝒱.c w) : Γ.Reg z.ker r := by
  exact (CollisionDescent.IsStalkV.descend 𝒱.stalk (CollisionDescent.hull 𝒱) Γ hg h).mono 𝒱.centre.ge

end View

end ArtinAllFields.EisensteinContinuation₃
