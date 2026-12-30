import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TorusLocalMinors.Flag
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YTorus2
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}

theorem isUni_map {R R' : Type} [CommRing R] [CommRing R'] (q : R →+* R') {up : Bool} {k : Mat n R} (hk : IsUni up k) :
    IsUni up (k.map q) :=
  ⟨fun i l h => by simp [hk.1 i l h], fun i => by simp [hk.2 i]⟩

theorem tri_map {R R' : Type} [CommRing R] [CommRing R'] (q : R →+* R') {up : Bool} {y : Mat n R}
    (hy : y ∈ Gal.tri n R up) : y.map q ∈ Gal.tri n R' up :=
  fun i l h => by simp [hy i l h]

theorem one_isUni {R : Type} [CommRing R] {up : Bool} : IsUni up (1 : Mat n R) :=
  ⟨fun i l h => Matrix.one_apply_ne fun e => by subst e; cases up <;> simp [Out] at h, fun i => Matrix.one_apply_eq i⟩

theorem eq_prod_incl (a : S.H) : a = ∏ v : S.primes, S.incl v.1 (S.proj v a) := by
  funext u
  show S.proj u a = S.proj u (∏ v : S.primes, S.incl v.1 (S.proj v a))
  rw [map_prod, Finset.prod_eq_single u]
  · exact (Pi.mulSingle_eq_same (M := fun v : F.Prime => v.H) u.1 (S.proj u a)).symm
  · intro v _ hv
    exact Pi.mulSingle_eq_of_ne (M := fun v : F.Prime => v.H) (fun e => hv (Subtype.ext e).symm) (S.proj v a)
  · simp

theorem emb_eq_prod (a : S.H) (s : Finset (Fin (n + 1))) :
    (fun i => if i ∈ s then a else 1 : S.Tor (n + 1)) = ∏ i ∈ s, S.emb i a := by
  funext l
  rw [Finset.prod_apply]
  show _ = ∏ i ∈ s, Pi.mulSingle (M := fun _ : Fin (n + 1) => S.H) i a l
  simp [Pi.mulSingle_apply, Finset.prod_ite_eq]

theorem prod_eq_one {M : Type} [CommMonoid M] (χ : F.G →* M) (hk : ∀ g ∈ clKer F.G S.set, χ g = 1) {a : S.H} (ha : a ∈ S.U) :
    ∏ v : S.primes, χ (locRep S a v) = 1 := by
  classical
  let χ' : F.G →* Mˣ := χ.toHomUnits
  have hk' : clKer F.G S.set ≤ χ'.ker := fun g hg => Units.ext (hk g hg)
  let ψ : S.LevelClassGroup →* Mˣ := QuotientGroup.lift (clKer F.G S.set) χ' hk'
  have e : ∀ v : S.primes, Cl.map (inf_le_right : v.1.D ≤ F.G) (Set.subset_univ S.set) (S.proj v a) =
      S.toCl (locRep S a v) := by
    intro v
    conv_lhs => rw [← Function.surjInv_eq (toCl_surjective v.1.D Set.univ) (S.proj v a)]
    show (QuotientGroup.mk _ : ArtinSoluble.Cl F.G S.set) = QuotientGroup.mk _
    refine congrArg _ (Subtype.ext ?_)
    simp [locRep]
  have h1 : (∏ v : S.primes, S.toCl (locRep S a v)) = 1 := by
    have : S.art a = 1 := ha
    rw [← this]
    simp only [← e, Fld.Lev.art, Fld.Lev.lift]
    generalize (Finset.univ : Finset S.primes) = s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.prod_insert hv, ih]
      rfl
  have := congrArg (fun c => ((ψ c : Mˣ) : M)) h1
  simp only [map_prod, map_one, Units.coe_prod, Units.val_one] at this
  exact this

theorem prod_one_add {R ι : Type} [CommRing R] (s : Finset ι) (c : ι → R) (t : R) :
    ∃ γ, ∏ v ∈ s, (1 + t * c v) = 1 + t * γ ∧
      ∀ {T : Type} [CommRing T] (q : R →+* T), q t = 0 → q γ = ∑ v ∈ s, q (c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun q _ => by simp⟩
  | insert a s ha ih =>
    obtain ⟨γ, e, hq⟩ := ih
    refine ⟨c a + γ + t * c a * γ, by rw [Finset.prod_insert ha, e]; ring, fun q hT => ?_⟩
    rw [Finset.sum_insert ha, map_add, map_add, map_mul, map_mul, hT, hq q hT]
    ring

section
variable {O A R : Type} [CommRing O] [PComplete p O] [CommRing A] [IsCNL A] [CommRing R] {ι : O →+* A} {f : A →+* R}
  {P : GPt F n A} {x : Pt O (S.Tor (n + 1)) R}

theorem local_data [IsLocalRing R] (h : IsLocPt b S P) (hS : S.IsDeep) (hx : P.ToTorus b S ι f x)
    (ht : ∀ j, f (P.t j) ∈ maximalIdeal R) (ho : (P.map f).InOrder S x.chr (maximalIdeal R)) {a : S.H}
    (hs : ∀ w : S.primes, Deep w.1 → S.proj w a = 1 ∨ (P.map f).Sep w) (v : S.primes) :
    ∃ u k, IsUni (!u) k ∧ (unipotentConj (P.map f).t k ((P.map f).x (locRep S a v))).y ∈ Gal.tri n R u ∧
      (∀ i, (unipotentConj (P.map f).t k ((P.map f).x (locRep S a v))).y i i = (x.chr (S.emb i (S.incl v.1 (S.proj v a)))).1) ∧
      ((Wild v.1 ∧ k = (P.map f).k v.1 ∧ u = up v.1) ∨
        (¬ Wild v.1 ∧ ((k = 1 ∧ (P.map f).x (locRep S a v) = 1) ∨ (u = true ∧ (P.map f).Sep v.1)))) := by
  have hg : locRep S a v ∈ Dec v.1 := inclusion_mem v.1 _
  by_cases hw : Wild v.1
  · refine ⟨up v.1, (P.map f).k v.1, isUni_map f (h.uni v.1), ?_, fun i => ?_, .inl ⟨hw, rfl, rfl⟩⟩
    · show ((P.map f).loc v.1 (locRep S a v)).y ∈ _
      rw [GPt.loc_map]; exact tri_map f (h.tri v.1 hw _ hg)
    · rw [← loc_locRep, chr_wild h hx hw hg i]; rfl
  · have hd : Deep v.1 := (hS _ (S.mem_primes.1 v.2)).resolve_left hw
    by_cases h1 : S.proj v a = 1
    · have hx1 : (P.map f).x (locRep S a v) = 1 := by
        have : P.x (locRep S a v) = 1 := x_eq_one_of_deep h hd (by
          rw [← QuotientGroup.eq_one_iff]
          exact (Function.surjInv_eq (toCl_surjective v.1.D Set.univ) (S.proj v a)).trans h1)
        show (P.x _).map f = 1
        rw [this, El.map_one]
      refine ⟨true, 1, one_isUni, ?_, fun i => ?_, .inr ⟨hw, .inl ⟨rfl, hx1⟩⟩⟩
      · rw [one_unipotentConj, hx1]; exact one_isUni.1
      · rw [one_unipotentConj, hx1, h1, map_one, map_one, map_one]; simp
    · have hsep := (hs v hd).resolve_left h1
      obtain ⟨k, hk, H⟩ := exists_flag_deep h hx ht ho v.2 hd hsep
      obtain ⟨H1, H2⟩ := H _ hg
      refine ⟨true, k, hk, H1, fun i => ?_, .inr ⟨hw, .inr ⟨rfl, hsep⟩⟩⟩
      rw [H2, loc_locRep]

omit [PComplete p O] in
theorem cut_expand (h : IsLocPt b S P) (j : Fin n) {a : S.H} (ha : a ∈ S.U)
    (u : S.primes → Bool) (k : S.primes → Mat n R) (hk : ∀ v, IsUni (!u v) (k v))
    (htri : ∀ v, (unipotentConj (P.map f).t (k v) ((P.map f).x (locRep S a v))).y ∈ Gal.tri n R (u v))
    (hdiag : ∀ v i, (unipotentConj (P.map f).t (k v) ((P.map f).x (locRep S a v))).y i i =
      (x.chr (S.emb i (S.incl v.1 (S.proj v a)))).1) :
    ∃ γ, (x.chr fun i => if j.succ ≤ i then a else 1).1 - 1 = f (P.t j) * γ ∧
      ∀ {T : Type} [CommRing T] (q : R →+* T), q (f (P.t j)) = 0 →
        q γ = ∑ v : S.primes, q ((unipotentConj (P.map f).t (k v) ((P.map f).x (locRep S a v))).e j *
          Ring.inverse (((P.map f).x (locRep S a v)).a (P.map f).t j)) := by
  classical
  set Q := P.map f with hQ
  let χ : F.G →* R :=
    { toFun := fun g => f ((P.x g).a P.t j)
      map_one' := by rw [h.one, a_one, map_one]
      map_mul' := fun g g' => by rw [h.mul, a_groupMul, map_mul] }
  have hχ : ∀ g, (Q.x g).a Q.t j = χ g := fun g => by
    show minor (f ∘ P.t) j ((P.x g).y.map f) - f (P.t j) * f ((P.x g).e j) = f (minor P.t j (P.x g).y - P.t j * (P.x g).e j)
    rw [map_sub, map_mul, map_minor]
  have h1 := prod_eq_one χ (fun g hg => by show f _ = 1; rw [a_has h j hg, map_one]) ha
  have hu : ∀ v, IsUnit (χ (locRep S a v)) := fun v =>
    isUnit_of_dvd_one (h1 ▸ Finset.dvd_prod_of_mem (fun v => χ (locRep S a v)) (Finset.mem_univ v))
  let e' : S.primes → R := fun v => (unipotentConj Q.t (k v) (Q.x (locRep S a v))).e j
  obtain ⟨γ, e, hq⟩ := prod_one_add Finset.univ (fun v => e' v * Ring.inverse (χ (locRep S a v))) (f (P.t j))
  have hfac : ∀ v : S.primes, ∏ i : Fin (n + 1) with j.1 < i.1, (x.chr (S.emb i (S.incl v.1 (S.proj v a)))).1 =
      χ (locRep S a v) * (1 + f (P.t j) * (e' v * Ring.inverse (χ (locRep S a v)))) := by
    intro v
    have := congrFun (IsUni.a_unipotentConj Q.t (hk v) (Q.x (locRep S a v))) j
    rw [hχ, El.a, minor_tri Q.t (htri v), sub_eq_iff_eq_add] at this
    simp only [hdiag] at this
    rw [this, mul_add, mul_one]
    have ee := Ring.mul_inverse_cancel _ (hu v)
    show _ + f (P.t j) * e' v = _
    linear_combination (-(f (P.t j) * e' v)) * ee
  refine ⟨γ, ?_, fun q hT => ?_⟩
  · have hfun : (fun i => if j.succ ≤ i then a else 1 : S.Tor (n + 1)) =
        ∏ i : Fin (n + 1) with j.1 < i.1, S.emb i a := by
      rw [← emb_eq_prod]
      funext i
      refine if_congr ?_ rfl rfl
      simp [Fin.le_def]
    rw [hfun, map_prod, Units.coe_prod]
    conv_lhs => rw [eq_prod_incl a]
    simp only [map_prod, Units.coe_prod]
    rw [Finset.prod_comm]
    simp only [hfac]
    rw [Finset.prod_mul_distrib, h1, one_mul, e]
    ring
  · rw [hq q hT]
    simp only [hχ]
    rfl

end
end ArtinAllFieldsProofs.YTorus2
