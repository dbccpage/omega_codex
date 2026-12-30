import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.PluckerCone.TorusMatrix
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisForms.Separation
noncomputable section
namespace ArtinSoluble.L.Rep.PluckerCone
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ Λ' O R A k ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ']
  [PComplete p Λ'] [CommRing O] [CommRing R] [CommRing A] [Algebra A R] [Field k] {S T : Lev D.K} {Q : ι → Marked p}
  {θ : Sys D Λ} {ρ : Det D.GK (ZMod p) Λ} {a : Λ} {x : 𝔸 D.B Λ S →+* R} {ξ : 𝔸 D.B Λ S →+* k} {r : MatRep D.GK (ZMod p) R} {ℓ : ι → ZMod p → R}

theorem isUnit_eul {Z : Set (Place p)} (hZ : ∀ w ∈ Z, (θ.H w).coeff 0 = 1 ∧
    ∀ φ : D.GK, w.IsFrob D.K φ → ∀ P : Λ[X], P.coeff 0 = 1 → IsUnit (x (at' D.B S φ P))) : IsUnit (x (θ.eul S Z)) :=
  finprod_mem_induction (s := {v : MulAction.orbitRel.Quotient D.K.toSubgroup (Place p) | v.out ∈ Z}) (fun y => IsUnit (x y))
    (by simp) (fun _ _ a b => by rw [map_mul]; exact a.mul b) fun v hv => by
      have hφ := Classical.epsilon_spec (Place.exists_isFrob D.K v.out)
      exact (hZ _ hv).2 _ (by rwa [inK, dif_pos hφ.1]) _ (by simpa [coeff_zero_eq_eval_zero] using (hZ _ hv).1)

theorem isUnit_det (h : ρ.map (x.comp (algebraMap Λ _)) = .of r) (b) {φ} (u : ∀ P : Λ[X], P.coeff 0 = 1 → IsUnit (x (at' D.B S φ P))) :
    IsUnit (1 - tw x b r φ).det := by
  have := u ((ρ.poly φ).comp (C (D.branch Λ b φ : Λ) * X)) (by simpa [coeff_zero_eq_eval_zero] using ρ.coeff_zero φ)
  rw [at', aeval_def, hom_eval₂, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, D.map_branch, ← eval_map, ← Det.map_poly, h, Det.of_poly,
    Amitsur.eval_charpolyRev] at this
  exact this

variable [Fintype ι] [DecidableEq ι]

theorem simple (h : ρ.map (x.comp (algebraMap Λ _)) = .of r) (L : θ.AreLines x Q r ℓ) (i) :
    IsUnit (x.comp (algebraMap Λ _) ((ρ.poly (frobeniusElements₂ D Q i)).derivative.eval 1)) := by
  have := Fix.simple_of_line (L.line i)
  rwa [← Det.of_poly, ← h, Det.map_poly, derivative_map, eval_one_map] at this

theorem line_tw (L : θ.AreLines x Q r ℓ) (i) : IsLineMat 1 (tw x θ.b r (frobeniusElements₂ D Q i)) (ℓ i) 0 0 := by
  rw [tw_eq (L.branch i) (L.through i)]; exact L.line i

theorem exists_adapted [CA.IsCNL A] [Algebra A k] {γ b r l} (h : Sound ξ γ b A r l) (e : eps p γ = 1) :
    ∃ τ, Adapted (K := D.K) A (tw ξ b r) S.S (ramificationClassKer S) γ τ l := by
  obtain ⟨v, hv, τ, hτ, inf⟩ := h.ram
  refine ⟨τ, (h.adapted e hv hτ fun o => ?_).1⟩
  obtain ⟨n, hn, e⟩ := o.exists_pow_eq_one
  exact (inf n hn).ne_zero (sub_eq_zero.2 (congrArg Units.val e))

theorem torusGaloisFormMatrix_of_genericKuriharaRelation [IsDomain Λ] (tie : θ.GenericKuriharaRelation₂ ρ) : θ.TorusGaloisFormMatrix ρ := by
  intro S ι k A _ _ _ _ _ _ Q a ξ r ℓ d s ha hξ _ h big hd
  obtain ⟨i⟩ := s.ne
  obtain ⟨r', ℓ', l, h', sound, L⟩ := s.exists_sound hξ ha h i
  obtain ⟨_, reg⟩ := exists_adapted sound (s.pivot i).eps
  obtain ⟨N, hN⟩ := s.exists_chart ((s.embeds hξ).2 a ha) (s.through hξ.ge)
  rw [(hN (.id k) ξ.id_comp h).eq, ← (hN (.id k) ξ.id_comp h').eq] at big ⊢
  exact (tie _ (s.pivot i) S A k ξ r' l (s.wide hξ i) h'.det sound ι Q ℓ' L (fun w n c => (s.room.dec w (n ∘ .inr) (.inr c)).imp fun _ => .imp_right (s.off hξ))
    d hd (separates_of_big reg.toRegular s.toIsNew (line_tw L) big)).1

variable [IsLocalRing R]

theorem line_res (L : θ.AreLines x Q r ℓ) (i) : IsLineMat 1 ((tw x θ.b r).base (ResidueField R) (frobeniusElements₂ D Q i)) (residue R ∘ ℓ i) 0 0 := by
  simpa using (line_tw L i).map (residue R)

variable [CA.IsCNL A] [IsDomain Λ]

theorem Site.near (s : Site S Q θ ρ a) (tie : θ.TorusGaloisFormMatrix ρ) (u : IsUnit (x (algebraMap Λ _ a))) (t : ∀ i, chi x (frobeniusElements₂ D Q i) = 1) (h : At A Q ρ x r ℓ)
    (big : Fintype.card (PluckerIndex D.K (ZMod p)) ≤
      (forms (K := D.K) A ((tw x θ.b r).base (ResidueField R)) S.S Q fun i => residue R ∘ ℓ i).finrank (ResidueField R))
    {d} (hd : θ.IsKurihara₂ x Q d) : Near (forms (K := D.K) A (tw x θ.b r) S.S Q ℓ) d := by
  classical
  obtain ⟨k, _, ξ, hξ, frac⟩ := exists_frac s.isPrime
  have le := thru_le.2 (Set.forall_mem_range.2 t)
  obtain ⟨O, _, _, y, g, f, hg, _, rfl, rfl⟩ := exists_local ξ x (hξ.le.trans le)
  have ty := s.through (hξ.ge.trans (RingHom.ker_comp_of_injective y hg).le)
  have uy := isUnit_of_map_unit f _ u
  obtain ⟨N, hN⟩ := s.exists_chart uy ty
  obtain ⟨d, hd'⟩ := ty.exists_isKur
  obtain rfl := (s.through le).unique hd (hd'.map f)
  obtain ⟨_, r₁, ℓ₁, h₁, -⟩ := s.exists_at (x := g.comp y) (uy.map g)
  have c₀ := hN ((residue R).comp f) (RingHom.comp_assoc ..) h.residue
  have c₁ := hN g rfl h₁
  rw [tw_comp] at c₀
  obtain ⟨L, hL⟩ := c₀.exists_inv big
  refine (hN f rfl h).near hg c₀ big c₁ (Polar.half_pos (D.E.complex.mono D.K_le_E)) <| tie s (fun e => u.ne_zero (by rw [e, map_zero, map_zero])) hξ frac h₁
    (c₁.injective_iff.1 (Function.LeftInverse.injective (g := (L.map g).vecMul) fun v => ?_)) (hd'.map g)
  simp only [Matrix.vecMul_vecMul, ← Matrix.map_mul, hL, Matrix.map_one _ g.map_zero g.map_one, Matrix.vecMul_one]

theorem near_of_separates (tie : θ.TorusGaloisFormMatrix ρ) (hρ : IsDet ρ θ.H) (hr : ρ.map (x.comp (algebraMap Λ _)) = .of r) {γ l} (h : Sound x γ θ.b A r l)
    (L : θ.AreLines x Q r ℓ) (sep : Separates (K := D.K) A ((tw x θ.b r).base (ResidueField R)) S.S Q fun i => residue R ∘ ℓ i)
    (rep : (tw x θ.b r).IsRep A S.S) {d} (hd : θ.IsKurihara₂ x Q d) : Near (forms (K := D.K) A (tw x θ.b r) S.S Q ℓ) d := by
  obtain ⟨big, ne⟩ := big_of_separates h.regular L.toIsNew (line_res L) sep
  obtain ⟨v, hv, -⟩ := h.ram
  obtain ⟨T, le, room, un⟩ := exists_room x h.good L.toIsNew L.good hv
  obtain ⟨e, -, he⟩ := Det.irreducibleAt_of_span (G₀ := ⊤) (det_comp hr (residue R)) <| top_unique <| h.regular.spans.ge.trans <| Submodule.span_le.2 <| by
    rintro _ ⟨g, rfl⟩
    rw [MatRep.base, ← tw_comp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, trivial, rfl⟩)
  have new (i) : (Q i).w ∉ T.S := fun m => (un _ ⟨m, L.not_mem i⟩).1 (L.toIsNew.isReps.mem i)
  have s : Site T Q θ ρ ((ρ.gram e).det * ∏ i, (ρ.poly (frobeniusElements₂ D Q i)).derivative.eval 1) :=
    ⟨⟨L.deep, new, L.inj⟩, room, hρ, ne, L.unr, L.good, L.ell, L.root, L.branch, ⟨e, dvd_mul_right _ _⟩,
      fun i => Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _⟩
  have np {w} (m : w ∈ T.S \ S.S) : w ∉ pPlaces p := (m.2 <| S.level.pPlaces_subset ·)
  obtain ⟨n, P, hP, eP⟩ := exists_marks (K := D.K) (Z := S.S ∪ primes D.K Q) (T.level.toIsPrimeSet.diff S.level.stable)
    fun w m => ⟨room.good.deep w m.1 (np m), not_or_intro m.2 (un w m).1⟩
  have u (i) := isUnit_det hr θ.b ((un _ (eP.le (hP.isReps.mem i))).2 (frobeniusElements₂ D P i) ((coe_φ (hP.deep i)).symm ▸ (hP.deep i).isFrob))
  rw [← forms_level h.regular.toTame L.toIsNew h.regular.rep (line_res L) hP fun i => by
    have := (u i).map (residue R); rwa [RingHom.map_det, map_sub, map_one] at this] at big
  rw [← forms_level h.regular.toTame L.toIsNew rep (line_tw L) hP u]
  rw [eP, Set.union_diff_cancel le, ← tw_push le (.id Λ)] at big ⊢
  obtain ⟨c, hc⟩ := (isUnit_eul (θ := θ) (x := x) (Z := T.S \ S.S) fun w m =>
    ⟨θ.normRel.coeff_zero w (m.2 <| h.good.R_subset ·) (room.good.good w m.1 (np m)) (room.good.deep w m.1 (np m)), (un w m).2⟩).exists_left_inv
  rw [← one_smul R d, ← hc, mul_smul]
  refine (s.near tie ?_ (by rw [chi_push]; exact L.through) (At.push ⟨h.base, (Det.map_map ..).trans hr, L.line⟩ le) big (hd.raise le new)).map c id
    fun z => Polar.smul_mem_forms h.regular.complex c
  rw [RingHom.comp_apply, Fix.push_algebraMap, RingHom.id_apply, ← RingHom.comp_apply, map_mul, map_prod]
  exact ((residue_ne_zero_iff_isUnit _).1 he).mul (IsUnit.prod_univ_iff.2 (simple hr L))

theorem _root_.ArtinSoluble.L.Rep.Sys.TorusGaloisFormMatrix.tie_of_torusGaloisFormMatrix (tie : θ.TorusGaloisFormMatrix ρ) (hρ : IsDet ρ θ.H) : θ.KuriharaIdentity ρ := by
  intro γ hγ S A R _ _ _ _ _ x r l hr h ι _ _ Q ℓ L
  obtain ⟨j, _, hj⟩ := h.base
  have rep := WideToriPoints.isRep_tw j hj h.good h.rep θ.b
  obtain ⟨v, hv, τ, hτ, inf⟩ := h.ram
  have res : Sound ((residue R).comp x) γ θ.b A (MatRep.map r (residue R)) (residue R ∘ l) :=
    ⟨h.good, (At.residue ⟨h.base, hr, L.line⟩).base, h.rep.base _, by rw [tw_comp]; exact Vec.regular_map (.id A) h.regular _ fun _ => rfl,
      ⟨v, hv, τ, hτ, fun n hn => by have := (inf n hn).map (residue R); rwa [map_sub, map_pow, map_one] at this⟩,
      (congrArg (Units.map (residue R).toMonoidHom) h.through).trans (map_one _), h.branch, by simpa using h.line.map (residue R)⟩
  obtain ⟨n, P, co, new, sep⟩ := (exists_adapted res hγ.eps).choose_spec.exists_separates (isPrimeSet_primes _ Q)
  rw [tw_comp] at sep
  have L' := co.areLines (θ := θ) h.good h.through h.branch hγ.good hγ.ell (fun i => co.H_eq h.good hρ hγ i ▸ hγ.root) h.rep h.line
  have M : θ.AreLines x (Sum.elim Q P) r (Sum.elim ℓ fun _ => l) := ⟨isNew_sum L.toIsNew L'.toIsNew new, Sum.rec L.unr L'.unr, Sum.rec L.good L'.good,
    Sum.rec L.ell L'.ell, Sum.rec L.root L'.root, Sum.rec L.branch L'.branch, Sum.rec L.through L'.through, Sum.rec L.line L'.line⟩
  obtain ⟨d, hd⟩ := (L.toThrough h.good).exists_isKur
  obtain ⟨d', hd'⟩ := (M.toThrough h.good).exists_isKur
  refine ⟨d, hd, (near_of_separates tie hρ hr h M (h.regular.separates_of_comp M.toIsNew (line_res M) .inr sep) rep hd').shrink h.regular.toTame
    M.toIsNew rep (line_tw M) .inl ((M.toThrough h.good).shrink .inl hd' hd) (IsUnit.prod_iff.2 fun i _ => ?_)⟩
  rw [map_neg, map_neg, ← hρ.frob _ (M.not_mem i <| h.good.R_subset ·) (M.good i) (M.deep i).deep (frobeniusElements₂ D _ i)
    ((coe_φ (M.deep i)).symm ▸ (M.deep i).isFrob) ((coe_φ (M.deep i)).symm ▸ M.ell i)]
  exact (simple hr M i).neg

end ArtinSoluble.L.Rep.PluckerCone
