import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AbsoluteClass.Homotopies
noncomputable section
open Function
namespace ArtinAllFields.Cx
open Ch Ab
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] {X : Side p K} {f : List (Set (GA K N)) → List (SubspaceFlagVertex K N) → ℤ}

theorem isCo_absZeta {R W : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] (hf : (tits K N).IsFam (dimX K N - 1) X.latAct X.good f)
    {S U₁ U₂ Φ e la} {c : Ker N N K R} (h : X.IsZetaDatum S U₁ U₂ Φ c la) (he : (X.absSite N R S).IsCocycle (dimX K N - 1) e) (π : Submodule R (GA K N → W)) :
    (X.sys (coef S U₂ π) .univ).IsCo (X.absZetaCo S U₁ U₂ Φ f e la (X.sys (coef S U₁ π) ∅).of) :=
  (isPull_sys h Cut.valid_tits π).isCo_pull hf (isCo_abs he)

theorem zeta_abs (hf : (tits K N).IsFund (dimX K N - 1) X.latAct X.good f) : ∃ u : ℤˣ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] S U₁ U₂ Φ
    (c : Ker N N K R) e la, X.IsZetaDatum S U₁ U₂ Φ c la → (X.absSite N R S).IsCocycle (dimX K N - 1) e → (X.absSite N R S).IsExact (e - absKer c) →
    NatHtpy (fun C : X.Coef N R S => (u : ℤ) • X.absZeta S U₁ U₂ Φ f e la C.π)
      fun C => (X.sys (coef S U₁ C.π) .univ).map _ id id ∘ₗ X.zetaGen S U₁ U₂ Φ c la _ _ := by
  obtain ⟨f', hf', face⟩ := exists_face N X
  obtain ⟨u, F, hF, l, r⟩ := hf'.glue hf hf.comm
  refine ⟨-u, fun R _ _ S U₁ U₂ Φ c e la h he ex => ?_⟩
  obtain ⟨H, a⟩ := null_stokes h he face ex
  obtain ⟨H', b⟩ := null_prism h he hF.1 l r
  have co C := ((a.co C).add (b.co C)).neg
  refine ⟨fun C => Sys.desc _ fun s x => -(H C s x + H' C s x), fun C C' φ m₂ m₁ => Sys.hom_ext fun s ne x hx => ?_,
    fun C => ⟨fun n _ => Sys.mem_of_deg _ fun s x hx l => ?_, fun x => ?_⟩⟩
  · simp only [LinearMap.comp_apply]
    rw [m₂.map_of hx, (co C).desc_of hx, (co C').desc_of (m₂.sub s ne x hx), map_neg, map_add, a.nat C C' φ (m₂.lin s ne) m₁ s x hx,
      b.nat C C' φ (m₂.lin s ne) m₁ s x hx, List.map_id]
  · rw [(co C).desc_of hx, ← l]; exact neg_mem (add_mem (a.deg C s x hx) (b.deg C s x hx))
  refine Sys.Ch.ind (fun s x hx => ?_) (fun x y a b => by simp only [map_add]; rw [add_sub_add_comm, a, b]; abel) x
  have o := (X.sys (coef S U₁ C.π) ∅).isCo_of
  have z := h.isCo (.sys C.π .univ fun _ _ _ _ => trivial) ⟨o.nil, o.lin, fun s x _ n => by rw [isSrc_sys.null s x n, Sys.of_zero], o.inv⟩
  simp only [Sys.map, List.map_id, id]
  rw [(co C).desc_d X.valid_sys hx, (co C).desc_of hx, ← z.2, z.1.desc_of hx, LinearMap.smul_apply, Side.absZeta, (isCo_absZeta hf.1 h he C.π).desc_of hx,
    ArtinSoluble.Z.K.cob_neg, ArtinSoluble.Z.K.cob_add, map_neg, map_add, ← neg_add, add_add_add_comm, ← a.eq C s x hx, ← b.eq C s x hx, Units.val_neg, neg_smul]
  abel

end ArtinAllFields.Cx
