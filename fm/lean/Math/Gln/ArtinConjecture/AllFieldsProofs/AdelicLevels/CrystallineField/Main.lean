import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineFixedField
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open PadicHodge.W PadicHodge.Z
variable {p : ℕ} [Fact p.Prime]

theorem fix_fixed {G : Subgroup (PadicHodge.Γ p)} (hc : IsClosed (G : Set (PadicHodge.Γ p))) :
    (IntermediateField.fixedField G).fixingSubgroup = G :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨G, hc⟩

theorem fd_fixed {G : Subgroup (PadicHodge.Γ p)} (ho : IsOpen (G : Set (PadicHodge.Γ p))) :
    FiniteDimensional ℚ_[p] (IntermediateField.fixedField G) := by
  have h : IsOpen ((IntermediateField.fixedField G).fixingSubgroup : Set (PadicHodge.Γ p)) := by
    rw [fix_fixed (G.isClosed_of_isOpen ho)]; exact ho
  exact (InfiniteGalois.isOpen_iff_finite _).1 h

theorem exists_sub {n : ℕ} {H : Subgroup (PadicHodge.Γ p)} {V : PadicHodge.LRep p n}
    {r : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} (h : PadicHodge.IsWeilDeligneRepOf H V r 0) :
    ∃ G ≤ H, IsOpen (G : Set (PadicHodge.Γ p)) ∧ (∀ x ∈ H, ∀ g ∈ G, x⁻¹ * g * x ∈ G) ∧
      (∀ g ∈ G, PadicHodge.Deg g 0 0 → r g = 1) ∧ ∀ g ∈ H, PadicHodge.Deg g 0 0 → r g = 1 → g ∈ G := by
  classical
  obtain ⟨H', W, h1, h2, h3, -, h5⟩ := wd_data h
  have mul : ∀ a ∈ H, ∀ b ∈ H, acT σX V (a * b) W.val = acT σX V a (acT σX V b W.val) := fun a ha b hb =>
    semilinearAction_mul σX_mul (h.1.2.1 a ha b hb) _
  let F : Subgroup (PadicHodge.Γ p) :=
    { carrier := {g | g ∈ H ∧ acT σX V g W.val = W.val}
      one_mem' := ⟨one_mem _, h3 _ (one_mem _)⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, by rw [mul _ a.1 _ b.1, b.2, a.2]⟩
      inv_mem' := fun {g} a => ⟨inv_mem a.1, by
        conv_lhs => rw [← a.2, ← mul _ (inv_mem a.1) _ a.1, inv_mul_cancel, h3 _ (one_mem _)]⟩ }
  obtain ⟨U, hU⟩ : ∃ U : Subgroup (PadicHodge.Γ p), U.Normal ∧ IsOpen (U : Set (PadicHodge.Γ p)) ∧ U ≤ H' := by
    have := H'.quotient_finite_of_isOpen h1
    have := H'.finiteIndex_of_finite_quotient
    exact ⟨H'.normalCore, inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ (H'.isClosed_of_isOpen h1)), H'.normalCore_le⟩
  let G : Subgroup (PadicHodge.Γ p) := ⨅ x : H, F.comap (MulAut.conj x.1).toMonoidHom
  have memG : ∀ g, g ∈ G ↔ ∀ x ∈ H, x * g * x⁻¹ ∈ F := fun g => by
    simp [G, Subgroup.mem_iInf]
  have hUG : U ≤ G := fun u hu => (memG u).2 fun x hx =>
    ⟨h2 (hU.2.2 (hU.1.conj_mem u hu x)), h3 _ (hU.2.2 (hU.1.conj_mem u hu x))⟩
  refine ⟨G, fun g hg => ?_, Subgroup.isOpen_mono hUG hU.2.1, fun x hx g hg => ?_, fun g hg hd => ?_,
    fun g hg hd hr => ?_⟩
  · simpa using ((memG g).1 hg 1 (one_mem _)).1
  · refine (memG _).2 fun y hy => ?_
    have e : y * (x⁻¹ * g * x) * y⁻¹ = (y * x⁻¹) * g * (y * x⁻¹)⁻¹ := by group
    rw [e]
    exact (memG g).1 hg _ (mul_mem hy (inv_mem hx))
  · have hF := (memG g).1 hg 1 (one_mem _)
    simp only [one_mul, inv_one, mul_one] at hF
    have e := h5 g hF.1 hd
    rw [hF.2] at e
    exact alg_inj ((W.isUnit.mul_left_cancel (e.symm.trans (mul_one _).symm)).trans
      (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  · refine (memG g).2 fun x hx => ?_
    have hgW : acT σX V g W.val = W.val := by
      rw [h5 g hg hd, hr, Matrix.map_one _ (map_zero _) (map_one _), mul_one]
    have hy := inv_mem hx
    obtain ⟨c, c1, c2⟩ := quot hU.2.1 W (acT σX V x⁻¹ W.val) (fun u hu => h3 u (hU.2.2 hu)) (fun u hu => by
      have hu' := hU.1.conj_mem u hu x
      rw [← mul _ (h2 (hU.2.2 hu)) _ hy, show u * x⁻¹ = x⁻¹ * (x * u * x⁻¹) by group,
        mul _ hy _ (h2 (hU.2.2 hu')), h3 _ (hU.2.2 hu')])
    have fixc : c.map (PadicHodge.algClosureTensorMap (σT ℤ_[p] g)) = c := Matrix.ext fun i j =>
      inertia_fixes_tensor_of_subgroup_fixes hU.2.1 (fun u hu => congrFun (congrFun (c2 u hu) i) j) hd
    refine ⟨mul_mem (mul_mem hx hg) hy, ?_⟩
    rw [mul _ (mul_mem hx hg) _ hy, semilinearAction_mul σX_mul (h.1.2.1 x hx g hg)]
    have e : acT σX V g (acT σX V x⁻¹ W.val) = acT σX V x⁻¹ W.val := by
      rw [c1, ac_mul, hgW, fixc]
    rw [e, ← mul _ hx _ hy, mul_inv_cancel, h3 _ (one_mem _)]

theorem field {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (hk : IsGround C k)
    (V : PadicHodge.LRep p C.N) (g : 𝔾 p)
    (hv : ∃ 𝒦 : PField p, IsGaloisTower₂ (C.B.fld (.ofField p k) g) 𝒦 ∧ IsCrys 𝒦 (hodge C w) V)
    (rW : PadicHodge.Γ p → Matrix (Fin C.N) (Fin C.N) (PadicHodge.Qp p))
    (hW : PadicHodge.IsWeilDeligneRepOf (C.B.fld (.ofField p k) g).fixingSubgroup V rW 0) (s : PadicHodge.Γ p)
    (hs : s ∈ (C.B.fld (.ofField p k) g).fixingSubgroup) (h0 : PadicHodge.Deg s 0 0)
    (hσ : PadicHodge.σF s (PadicHodge.pb p) = PadicHodge.pb p) (he : ¬ (p : ℤ_[p]) ^ 2 ∣ epsL s - 1) (h1 : rW s = 1) :
    ∃ 𝒦 : PField p, FiniteDimensional ℚ_[p] 𝒦 ∧ IsGaloisTower₂ (C.B.fld (.ofField p k) g) 𝒦 ∧ KPlain 𝒦 ∧
      IsCrys 𝒦 (hodge C w) V := by
  obtain ⟨𝒦₀, -, hc₀, hw₀⟩ := hv
  obtain ⟨G, hGH, hGo, hGn, hG1, hGI⟩ := exists_sub hW
  have hfix : (IntermediateField.fixedField G).fixingSubgroup = G := fix_fixed (G.isClosed_of_isOpen hGo)
  have hfd := fd_fixed hGo
  have hsG : s ∈ G := hGI s hs h0 h1
  have hD : HasDeg s 0 := fun x hx => by simpa using h0 x hx
  have hmu : ∀ t ∈ (C.B.fld (.ofField p k) g).fixingSubgroup, (p : ℤ_[p]) ∣ epsL t - 1 := by
    intro t ht
    rw [C.B.fixingSubgroup_fld] at ht
    exact ((hk.loc g t).1 ht).2
  have hcr : PadicHodge.Crys G V := (PadicHodge.weilDeligne_laws.cris _ _ _ _ _ hW).2.2 rfl G hGH hGo hG1
  have hres : ∀ (A : Subgroup (PadicHodge.Γ p)), PadicHodge.Crys A V → G ⊓ 𝒦₀.fixingSubgroup ≤ A → ∀ γ M,
      PadicHodge.HasHT A V γ M ↔ PadicHodge.HasHT (G ⊓ 𝒦₀.fixingSubgroup) V γ M := fun A hA hle γ M => by
    have r := (PadicHodge.local_admissibility_laws p).res _ A (G ⊓ 𝒦₀.fixingSubgroup) V V 1 1 (hGo.inter hc₀.1.1)
      (fun u hu => by simpa using hle hu) (fun u _ => by simp)
    simpa using (r.2.2.2.1 ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ hA))).2 γ M
  refine ⟨_, hfd, Relation.ReflTransGen.single ⟨?_, ?_⟩, ⟨⟨hfd, ?_, ⟨s, ?_, hD, he⟩⟩, ⟨s, ?_, hD, hσ, he⟩⟩, ?_⟩
  · exact (IntermediateField.le_iff_le _ _).2 hGH |>.trans' le_rfl
  · intro t ht x hx
    rw [IntermediateField.mem_fixedField_iff] at hx ⊢
    intro u hu
    have := hx _ (hGn t ht u hu)
    simp only [AlgEquiv.mul_apply] at this
    have := congrArg t this
    simpa [AlgEquiv.aut_inv] using this
  · rw [hfix]; exact fun t ht => hmu t (hGH ht)
  · rw [hfix]; exact hsG
  · rw [hfix]; exact hsG
  · refine ⟨by rw [hfix]; exact hcr, fun γ => ?_⟩
    rw [hfix]
    exact (hres G hcr inf_le_left γ _).2 ((hres _ hc₀ inf_le_right γ _).1 (hw₀ γ))

end ArtinAllFieldsProofs.CrystallineFixedField
