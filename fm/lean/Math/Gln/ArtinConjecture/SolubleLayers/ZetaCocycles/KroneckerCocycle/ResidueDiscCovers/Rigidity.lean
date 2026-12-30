import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.InertiaEquivariance
noncomputable section
open Matrix NumberField Filter Topology
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  {𝔾 : Grp k p} {Y : CoverType 𝔾 X.ι X.Φ X.conn} {ev : AuxiliaryCoverData 𝔾}

open TowerGerms ArtinSoluble.C.Rec.Disc

theorem IsUnif.isWitt (h : IsUnif X Y ev) : IsWitt X ev := fun F ⟨U, u, z, m⟩ => by
  classical
  have i := germ_sec u (z rfl) m
  refine (isSeries_coeff (h.mem i)).mem fun a => Inertia.mem
    ((Disc.norm_le_iff (h.mem i)).1 (h.bound i u (z rfl) fun y j => wittSubring_le_integers (m.2 y j)) a) fun g => ?_
  obtain ⟨t, A⟩ := g.exists_acts 𝔾.D
  exact g.s.eq_symm_apply.1 (by simpa only [ev_fix h A u (z rfl) m] using congrFun ((acts A).series (h.mem i)).coeff_eq a)

theorem IsUnif.exists_idele (h : IsUnif X Y ev) (X' : CMTypeData k p) (Y' : CoverType 𝔾 X'.ι X'.Φ X'.conn)
    (H : ∃ ev', IsUnif X' Y' ev') (S : ∀ b : (Af k)ˣ, (∀ w ∉ X.mixed, b.val w = X'.b.val w) → X.Same { X' with b := b })
    (hv : idem X.mixedᶜ • Y'.v = idem X.mixedᶜ • Y.v) : ∃ b, X.Same { X' with b := b } ∧ IsUnif { X' with b := b } Y' ev := by
  have s : X.Same X' := S X'.b fun _ _ => rfl
  obtain ⟨ev', h'⟩ := H
  obtain ⟨a, e⟩ := exists_scalar h (ev_same s h'.1)
  obtain ⟨a', e'⟩ := exists_scalar h' (ev_same (same_symm s) h.1)
  have I {b c : Af k} (e : ∀ {U F}, X.IsTube U → 0 ∈ U → F ∈ X.sec ⊤ U → ev Unit F (fun _ => b • Y.v) = ev Unit F fun _ => c • Y.v) (w) (m : w ∈ X.conn) :
      Ad.ev w b = Ad.ev w c := by
    have : toTor X b = toTor X c := (frame Unit Y).zeros.inj <| sep h fun l G => by
      obtain ⟨c, z, d⟩ := ResidueDiscFormalGroup.At.ex G.2
      have t := l.level.tors
      rw [v_toTor, v_toTor]
      exact e ⟨_, t, c, rfl⟩ ((zero_tube t).2 z) ⟨(CMTypeData.TowerAvatar.Reg.alg_ex ⟨_, t, d.isFn.isReg⟩ t Set.inter_subset_left).limit, by simp⟩
    simpa [toTor, Ad.ev_idem, m] using congrArg (fun a => Ad.ev w (a.1 ())) this
  have A := I (b := a * a') (c := 1) fun u z m => by
    rw [one_smul, e' (germ_same s (germ_sec u z m)) fun _ => Y.v, e (germ_sec u z m), mul_smul]; rfl
  have B := I (b := a * idem X.mixedᶜ) (c := idem X.mixedᶜ) fun u z m => by
    have i : (toTor X (idem X.mixedᶜ)).1 ∈ zeroAt X.mixed := fun _ w m => show Ad.ev w (idem X.conn * idem X.mixedᶜ) = 0 by simp [Ad.ev_idem, m]
    have := (ev_core h' ((s.tube _ _).2 u) z ((s.sec _ _ _ u).ge m) (by rw [s.conn]; exact (toTor X _).2) (by rwa [s.mixed])).trans
      (ev_core h u z m (toTor X _).2 i).symm
    simpa only [toTor, mul_smul, Y.supp, hv, e (germ_sec u z m), Pi.smul_def] using this
  let u := Units.mkOfMulEqOne (idem X.conn * (a' - 1) + 1) (idem X.conn * (a - 1) + 1) <| Ad.ev_ext fun w => by
    by_cases m : w ∈ X.conn <;> simp [Ad.ev_idem, m]
    simpa [mul_comm] using A w m
  have one (w) (i : w ∉ X.mixed) : Ad.ev w u.val = 1 := by
    by_cases m : w ∈ X.conn <;> simp [u, Ad.ev_idem, m]
    simpa [show Ad.ev w a = 1 by simpa [Ad.ev_idem, i] using B w m] using A w m
  have s' := S (X'.b * u) fun w m => show Ad.ev w (X'.b.val * u.val) = Ad.ev w X'.b.val by simp [one w m]
  exact ⟨_, s', change_idele h' u (fun w m => one w fun i => m (s.conn.ge i.1)) (ev_same (same_symm s') h.1)
    fun g x => (e' g x).trans (congrArg _ (funext fun i => by simp [u, add_smul, mul_smul, Y.supp, sub_smul]))⟩

end ArtinSoluble.Z.K.ResidueDiscCover
