import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.Join
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open PerfectRings PerfectRings.Meas
open ArtinSoluble.Z.K (cob cob_apply map_cob cob_map)
variable {p : ℕ} [hp : Fact p.Prime] {E 𝔞 𝔟 k J : Type} [Field E] [CharZero E] [Field k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
  [AddCommGroup 𝔞] [Module E 𝔞] [TopologicalSpace 𝔞] [Tate 𝔞] [ContinuousConstSMul E 𝔞] [One 𝔞]
  [AddCommGroup 𝔟] [Module E 𝔟] [TopologicalSpace 𝔟] [Tate 𝔟] [ContinuousConstSMul E 𝔟] [One 𝔟] [Fintype J] [DecidableEq J]
  {ω : GL J E →* k} {n : ℕ} (D : Kernel p E 𝔞 𝔟 k) (e : Fin n ≃ J)

include D

theorem lam_le {S T : Set (J → E)} (h : ∀ v ∈ S, ∃ w ∈ T, ∃ a : E, a • w = v) : Lam 𝔟 k S ≤ Lam 𝔟 k T := fun g m => by
  obtain ⟨K, c, -⟩ := Tate.large (∅ : Set (J → 𝔞)) isCompact_empty
  have : (D.arr J).ArrangementSubalgebra S ≤ (D.arr J).ArrangementSubalgebra T := sup_le_sup_left (iSup₂_le fun v m => by
    obtain ⟨w, k, a, rfl⟩ := h v m
    exact le_iSup₂_of_le w k ((D.valid J).K_smul a w)) _
  simpa [cs] using D.apply_mem_Lam_of_mem_Oh (this (D.smul_mem_arrangementFunctions (isSch_cs c 0) m)) 0

theorem isRes {tr z} (ht : IsTr (𝔟 := 𝔟) ω n tr) (t : (cube 𝔟 ω).Tot ⊤ z) (cl : cob z = 0)
    (ma : ∀ s f, massPs (z (List.map (·, none) s) f) = tr (s.map Heis.heisenbergToAffineFst) f.1) :
    IsRes E fun φ => z ((1, none) :: .ofFn fun i => (1, some (stdVec E (e i)))) (toSc φ) := by
  have mem (s f) : z s f ∈ Lam 𝔟 k (Subtype.val '' (some ⁻¹' lab s)) := opt_ind (· ≤ ofCube (Lam 𝔟 k) (some ⁻¹' lab s)) _ bot_le le_rfl (t.mem s f)
  set top : List (Heis E 𝔟 k J × _) := (1, none) :: .ofFn fun i => (1, some (stdVec E (e i)))
  have key (a : Heis E 𝔟 k J) (c : E) (h : ∀ v, c • v = a.g.a.γ.val.mulVec v) (f) :
      z top (heisRep a f) - ω a.g.a.γ • psRep a (z top f) ∈ lower (Lam 𝔟 k) (std E) := by
    rw [show ω a.g.a.γ • psRep a (z top f) = _ from (t.inv a top f).symm, List.map_cons, List.map_ofFn]
    refine top_sub (closed_apply cl _) (lower (Lam 𝔟 k) (std E)).toAddSubgroup _ _ _ _ (fun s k => ?_) fun i s k => Submodule.mem_iSup_of_mem (e i) (lam_le D ?_ (mem s _))
    · have : none ∉ lab s := fun ⟨x, m, e⟩ => by obtain ⟨j, rfl | rfl⟩ := k x m <;> cases e
      simpa [opt, this] using t.mem s (heisRep a f)
    · rintro _ ⟨v, ⟨x, m, eq⟩, rfl⟩
      obtain (rfl | rfl) | ⟨j, ne, rfl | rfl⟩ := k x m <;> cases eq
      exacts [⟨_, ⟨e j, e.injective.ne ne, rfl⟩, c, h _⟩, ⟨_, ⟨e j, e.injective.ne ne, rfl⟩, 1, one_smul _ _⟩]
  refine ⟨fun φ _ => lam_mono ?_ (mem _ _), fun c φ ψ a b => ?_, fun u φ h => ?_, fun a => ⟨ω (.scalar J a), fun φ h => ?_⟩, ?_⟩
  · rintro _ ⟨v, ⟨x, m, eq⟩, rfl⟩
    obtain rfl | ⟨i, rfl⟩ := (List.mem_cons.1 m).imp_right List.mem_ofFn.1 <;> cases eq
    exact ⟨_, rfl⟩
  · obtain rfl | ne := eq_or_ne c 0
    · simp
    rw [toSc_eq (heisRep (⟨1, 0, 0, .mk0 c ne⟩ : Heis E 𝔟 k J) (toSc φ) + toSc ψ) (by simp [heisRep_apply, affAct_symm, toSc_val, a, b]), t.add]
    simpa [psRep_apply] using key ⟨1, 0, 0, .mk0 c ne⟩ 1 (by simp) (toSc φ)
  · rw [toSc_eq (heisRep (⟨1, u, 0, 1⟩ : Heis E 𝔟 k J) (toSc φ)) (by simp [heisRep_apply, affAct_symm, toSc_val h])]
    simpa [psRep_apply] using key ⟨1, u, 0, 1⟩ 1 (by simp) (toSc φ)
  · let g : Sym E 𝔟 k J := ⟨⟨0, .scalar J a⟩, 1, continuous_const⟩
    have (l : _) : mat 𝔟 (Matrix.GeneralLinearGroup.scalar J a)⁻¹.val l = (a : E)⁻¹ • l := by
      rw [← map_inv]; ext; simp [mat_apply, form_apply, Matrix.diagonal_apply, -map_inv]
    rw [toSc_eq (heisRep (Heis.ofSym g) (toSc φ)) (by simp [heisRep_apply, affAct_symm, toSc_val h, ← this, g])]
    simpa [psRep_apply, Sym.aut_gl (g := g) rfl] using key (Heis.ofSym g) a (by simp [g]) (toSc φ)
  obtain ⟨u, U, te, per, ne⟩ := ht.ne
  have m := OrientedSphereDiagram.indicator_mem_schwartz (k := k) te.1 te.2
  have h : IsSch (U.indicator (M := k) 1) := ⟨m.1.continuous, m.2⟩
  refine ⟨_, h, fun low => ne ?_⟩
  have mo : Monotone (ofCube (E := E) (J := J) (Lam 𝔟 k)) := fun _ _ l => lam_mono (Set.image_mono l)
  obtain ⟨b, nil, mb, eqv, eq⟩ := t.exists_prim (n := n) (m := toSc (U.indicator 1)) rfl mo (fun r l => by
    rw [← cech_eq]; exact D.lam_depth (·.2.2) (span_vec _) (by simpa [← Fintype.card_congr e] using l.ne))
    (link_at mo (fun s _ => t.mem s _) (fun s _ => closed_apply cl _ s) fun y my cy ey => by
      obtain ⟨b, m, k⟩ := D.lam_exact (u := fun x : Heis E 𝔟 k J × Vec E J => x.2.1) (·.2.2) ((Pi.basisFun E J).reindex e.symm) (fun i => (1, stdVec E (e i)))
        (by simp) (c := y) (fun s _ => by rw [cech_eq]; exact my s) (fun s _ => cy s) (by
          rw [ey _ (by simp), List.map_ofFn]
          refine (iSup_le fun i => le_iSup_of_le (e.symm i) (lam_mono ?_) : lower (Lam 𝔟 k) (std E) ≤ lower _ _) low
          rintro _ ⟨j, ne, rfl⟩; exact ⟨e.symm j, e.symm.injective.ne ne, by simp⟩)
      rw [cech_eq] at m
      exact ⟨b, fun s _ => m s, fun s l => sub_eq_zero.2 (k s l)⟩)
  let T (v : J → E) : Heis E 𝔟 k J := ⟨1, v, 0, 1⟩
  rw [← torus_cob (b := fun s => massPs (b (s.map (T ·, none)))) u (by simp [nil]) fun i s => ?_]
  · refine (Kron.kuhn_map _ (fun v => Heis.heisenbergToAffineFst (T v)) _).symm.trans (Kron.kuhn_congr fun s l _ => ?_)
    rw [← map_cob, ← cob_map, ← eq _ (by simpa)]
    simpa only [List.map_map, toSc_val h, comp_def] using (ma (s.map T) (toSc (U.indicator 1))).symm
  have : (s.map (u i + ·)).map (T ·, none) = (s.map (T ·, none)).map ((cube 𝔟 ω).mv (T (u i))) := by
    simp only [List.map_map]; exact List.map_congr_left fun v _ => Prod.ext (by ext1 <;> simp [T]) rfl
  obtain ⟨m, em⟩ : ∃ m, ps m = b (s.map (T ·, none)) := (lam_empty (E := E)).le (lam_mono (by simp [lab])
    (opt_ind (· ≤ ofCube (Lam 𝔟 k) _) _ bot_le le_rfl (mb (s.map (T ·, none)))))
  rw [this, eqv _ (by ext l; simp [heisRep_apply, affAct_symm, T, toSc_val h, Set.indicator_apply, ← per i (l - _)]), ← em]
  simp [psRep_apply, T]
  rw [← map_mul, massPs_ps, map_mul, mass_apply, δ_apply continuous_const, one_mul]

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
