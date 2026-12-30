import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.GaloisNumbers
noncomputable section
namespace ArtinSoluble.G.Base
open Iwasawa IsLocalRing

variable (p : ℕ) [Fact p.Prime] {A A' B B' G H ι : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing B'] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H] {U : OpenSubgroup H}

section
variable (f : A →+* B) (n : H ⧸ U.toSubgroup →* B)

def evalAt : Iwasawa A H →+* B := (MonoidAlgebra.liftNCRingHom f n fun _ _ => .all _ _).comp (proj U).toRingHom

@[simp] theorem evalAt_alg (a : A) : evalAt f n (algebraMap _ _ a) = f a := by simp [evalAt]
@[simp] theorem evalAt_of (h : H) : evalAt f n (of _ h) = n h := by simp [evalAt]

theorem map_evalAt (q : B →+* B') (x) : q (evalAt f n x) = evalAt (q.comp f) (q.toMonoidHom.comp n) x := by
  simp only [evalAt, RingHom.comp_apply]
  induction (proj U).toRingHom x using MonoidAlgebra.induction_linear <;> simp [*]

theorem evalAt_mapCoeff (j : A' →+* A) (x) : evalAt f n (mapCoeff H j x) = evalAt (f.comp j) n x := by
  simp only [evalAt, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, proj_mapCoeff]
  induction proj U x using MonoidAlgebra.induction_linear <;> simp [*]

theorem evalAt_mem (R : Subring B) (hf : ∀ a, f a ∈ R) (hn : ∀ h, n h ∈ R) (x) : evalAt f n x ∈ R := by
  simp only [evalAt, RingHom.comp_apply]
  induction (proj U).toRingHom x using MonoidAlgebra.induction_linear <;> simp [*, add_mem, mul_mem]

end

variable [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] [PComplete p A'] (γ : G →ₜ* H)

variable (A) in
def comul : Iwasawa A G →+* Iwasawa (Iwasawa A G) H := ((prodEquiv (p := p) A G H).toAlgHom.comp (push A ((ContinuousMonoidHom.id G).prod γ))).toRingHom

@[simp] theorem comul_alg (a : A) : comul p A γ (algebraMap _ _ a) = algebraMap (Iwasawa A G) _ (algebraMap _ _ a) := AlgHom.commutes _ _
@[simp] theorem comul_of (g : G) : comul p A γ (of _ g) = algebraMap _ _ (of A g) * of _ (γ g) := by simp [comul]

instance [IsLocalRing A] : IsLocalHom (comul p A γ) :=
  ⟨fun x h => (isLocalHom_push (p := p) _).1 x ((isUnit_map_iff (prodEquiv (p := p) A G H) _).mp h)⟩

variable (f : Iwasawa A G →+* B) (n : H ⧸ U.toSubgroup →* B)

def twPt : Iwasawa A G →+* B := (evalAt f n).comp (comul p A γ)

@[simp] theorem twPt_alg (a : A) : twPt p γ f n (algebraMap _ _ a) = f (algebraMap _ _ a) := by simp [twPt]
@[simp] theorem twPt_of (g : G) : twPt p γ f n (of _ g) = f (of _ g) * n (γ g) := by simp [twPt]

theorem comp_twPt (q : B →+* B') : q.comp (twPt p γ f n) = twPt p γ (q.comp f) (q.toMonoidHom.comp n) := RingHom.ext fun _ => map_evalAt _ _ _ _

theorem twPt_mapCoeff (j : A' →+* A) (x) : twPt p γ (f.comp (mapCoeff G j)) n x = twPt p γ f n (mapCoeff G j x) := by
  simp [twPt, comul, push_mapCoeff, prodEquiv_mapCoeff, evalAt_mapCoeff]

theorem twPt_push [IsLocalRing A] [IsNoetherianRing A] (f : Iwasawa A H →+* B) :
    twPt p γ (f.comp (push A γ).toRingHom) n = (twPt p (.id H) f n).comp (push A γ).toRingHom := by
  have := ringHom_ext' (p := p) (maximalIdeal _) (F := (comul p A (.id H)).comp (push A γ).toRingHom)
    (F' := (mapCoeff H (push A γ).toRingHom).comp (comul p A γ)) (PComplete.mem_maximalIdeal p _)
    (fun g h => by simpa using (h.map (aug _ _)).map (aug A H)) (by simp) (by simp)
  exact RingHom.ext fun x => ((congrArg (evalAt f n) (RingHom.congr_fun this x)).trans (evalAt_mapCoeff _ _ _ _)).symm

variable {p}

theorem through_of_agree {K : LimitField p} {θ : System K.toSubgroup A} {S} {Q : ι → Marked p} {f F : Iwasawa A (Cl K.toSubgroup S) →+* B}
    (t : θ.Through S Q f) (hA : ∀ a, F (algebraMap A _ a) = f (algebraMap A _ a))
    (hG : ∀ g : K.toSubgroup, eps p g = 1 → F (of A (toCl _ S g)) = f (of A (toCl _ S g))) : θ.Through S Q F := by
  have key : ∀ {q : Marked p}, q.IsDeep K → ∀ P : Polynomial A, F (P.aeval (of A (cl K.toSubgroup S q.φ))) = f (P.aeval (of A (cl K.toSubgroup S q.φ))) :=
    fun {q} h P => by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.hom_eval₂, cl_coe ⟨q.φ, h.isFrob.mem⟩, hG _ (h.deep.2 ⟨h.isFrob.mem_D, h.isFrob.mem⟩)]
      congr 1; exact RingHom.ext hA
  exact ⟨⟨t.odd, t.complex, t.normRel, t.rich.mono t.normRel.level fun q h _ _ u => by rwa [System.euler, key h]⟩, t.deep, t.notMem, t.inj,
    fun i => (key (t.deep i) _).trans (t.root i), fun i => by rw [System.cofactor, key (t.deep i)]; exact t.simple i⟩

end ArtinSoluble.G.Base
